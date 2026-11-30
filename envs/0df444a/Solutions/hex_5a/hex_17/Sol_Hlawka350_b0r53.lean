-- Prove2me | solution 1 for Hlawka350.b0r53
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:10:09.945128+00:00
-- url     : https://prove2.me/submissions/31cb0e59-4c3f-4b69-a100-530b88adedd5

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact
import Theorems.hex_d2.hex_15.Thm_HlawkaSchatten_DiagonalConstruction_antitoneOn_scalarEnvelope
import Theorems.hex_5c.hex_ab.Thm_HlawkaSchatten_DiagonalConstruction_exists_normalized_failure
import Theorems.hex_6c.hex_a4.Thm_HlawkaSchatten_DiagonalConstruction_normalized_pair_sum_le
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Theorems.hex_0e.hex_e0.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff4
import Theorems.hex_42.hex_3b.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_chart_positive
import Theorems.hex_86.hex_23.Thm_HlawkaSchatten_DiagonalCutoff4_nonnegative_of_split_curvature_margins
import Theorems.hex_04.hex_dc.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_main_injective
import Theorems.hex_52.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_majorant
import Theorems.hex_cc.hex_9e.Thm_HlawkaSchatten_DiagonalCutoff4_positive_chart_ratio
import Theorems.hex_bc.hex_c2.Thm_HlawkaSchatten_DiagonalCutoff6_signed_majorant

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
section

open scoped BigOperators

namespace HlawkaSchatten.LinearCertificate

structure Row (n : ℕ) where
  coefficient : Fin n → ℚ
  bound : ℚ

noncomputable def Row.eval {n : ℕ} (r : Row n) (x : Fin n → ℝ) : ℝ :=
  ∑ j, (r.coefficient j : ℝ)*x j

def combined {m n : ℕ} (rows : Fin m → Row n) (weights : Fin m → ℚ) : Row n where
  coefficient j := ∑ i, weights i*(rows i).coefficient j
  bound := ∑ i, weights i*(rows i).bound

def certificateBound {m n : ℕ} (rows : Fin m → Row n) (weights : Fin m → ℚ)
    (limit : ℚ) (goal : Row n) : ℚ :=
  (combined rows weights).bound + limit*(∑ j, |goal.coefficient j-(combined rows weights).coefficient j|)

theorem sound {m n : ℕ} (rows : Fin m → Row n) (weights : Fin m → ℚ)
    (limit : ℚ) (goal : Row n) (x : Fin n → ℝ)
    (hweights : ∀ i, 0 ≤ weights i)
    (hrows : ∀ i, (rows i).eval x ≤ ((rows i).bound : ℝ))
    (hlimit : ∀ j, |x j| ≤ (limit : ℝ))
    (hcertificate : certificateBound rows weights limit goal ≤ goal.bound) :
    goal.eval x ≤ (goal.bound : ℝ) := by
  let c := combined rows weights
  have heval : c.eval x = ∑ i, (weights i : ℝ)*(rows i).eval x := by
    change (∑ j, ((∑ i, weights i*(rows i).coefficient j : ℚ) : ℝ)*x j) = _
    push_cast
    calc
      _ = ∑ j, ∑ i, ((weights i : ℝ)*((rows i).coefficient j : ℝ))*x j := by
        simp only [Finset.sum_mul]
      _ = ∑ i, ∑ j, ((weights i : ℝ)*((rows i).coefficient j : ℝ))*x j := Finset.sum_comm
      _ = _ := by simp only [Row.eval,Finset.mul_sum,mul_assoc]
  have hc : c.eval x ≤ (c.bound : ℝ) := by
    rw [heval]
    change _ ≤ ((∑ i, weights i*(rows i).bound : ℚ) : ℝ)
    push_cast
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrows i)
      (show (0:ℝ) ≤ (weights i : ℝ) by exact_mod_cast hweights i)
  have hres (j : Fin n) :
      ((goal.coefficient j-c.coefficient j : ℚ) : ℝ)*x j ≤
        (limit : ℝ)*(|goal.coefficient j-c.coefficient j| : ℚ) := by
    calc
      _ ≤ |((goal.coefficient j-c.coefficient j : ℚ) : ℝ)*x j| := le_abs_self _
      _ = |((goal.coefficient j-c.coefficient j : ℚ) : ℝ)| * |x j| := abs_mul _ _
      _ ≤ |((goal.coefficient j-c.coefficient j : ℚ) : ℝ)| * (limit : ℝ) :=
        mul_le_mul_of_nonneg_left (hlimit j) (abs_nonneg _)
      _ = _ := by push_cast; exact mul_comm ..
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hres j)
  rw [← Finset.mul_sum] at hsum
  unfold Row.eval at hc ⊢
  have hcast : ((certificateBound rows weights limit goal : ℚ) : ℝ) ≤ (goal.bound : ℝ) := by
    exact_mod_cast hcertificate
  change ((certificateBound rows weights limit goal : ℚ) : ℝ) ≤ _ at hcast
  unfold certificateBound at hcast
  change ((c.bound + limit*(∑ j, |goal.coefficient j-c.coefficient j|) : ℚ) : ℝ) ≤ _ at hcast
  push_cast at hcast hsum
  simp_rw [sub_mul,Finset.sum_sub_distrib] at hsum
  linarith only [hc,hsum,hcast]


end HlawkaSchatten.LinearCertificate

end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logScale : ℕ := 10^32

private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos

def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b

private theorem le_ceilDiv_mul (a b : ℕ) (hb : 0<b) : a≤ceilDiv a b*b := by
  have h₁ := Nat.mod_lt (a+b-1) hb
  have h₂ := Nat.mod_add_div' (a+b-1) b
  unfold ceilDiv
  omega

private theorem floorDiv_real (a b : ℕ) (hb : 0<b) :
    ((a/b:ℕ):ℝ)≤(a:ℝ)/b := by
  rw [le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceilDiv_real (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤(ceilDiv a b:ℝ) := by
  rw [div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast le_ceilDiv_mul a b hb

private noncomputable abbrev logScaled (a : ℕ) : ℝ := (a:ℝ)/logScale

private theorem scaledFloor (a b : ℕ) (hb : 0<b) :
    logScaled (a*logScale/b)≤(a:ℝ)/b := by
  calc
    _ ≤ (((a*logScale:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*logScale) b hb) logScale_real_pos.le
    _ = _ := by push_cast; field_simp [logScale_real_pos.ne']

private theorem scaledCeil (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤logScaled (ceilDiv (a*logScale) b) := by
  calc
    _ = (((a*logScale:ℕ):ℝ)/b)/logScale := by
      push_cast
      field_simp [logScale_real_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*logScale) b hb) logScale_real_pos.le

private theorem scaledFloorMul (a b : ℕ) :
    logScaled (a*b/logScale)≤logScaled a*logScaled b := by
  calc
    _ ≤ (((a*b:ℕ):ℝ)/logScale)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem scaledCeilMul (a b : ℕ) :
    logScaled a*logScaled b≤logScaled (ceilDiv (a*b) logScale) := by
  calc
    _ = (((a*b:ℕ):ℝ)/logScale)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le

def lowerLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => lowerLogPower a b n*b/logScale

def upperLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => ceilDiv (upperLogPower a b n*b) logScale

private theorem lowerLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : logScaled a≤r) (hb : logScaled b≤r^2) (j : ℕ) :
    logScaled (lowerLogPower a b j)≤r^(2*j+1) := by
  induction j with
  | zero => simpa [lowerLogPower] using ha
  | succ j ih =>
    rw [lowerLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (scaledFloorMul _ _).trans (mul_le_mul ih hb (by positivity) (by positivity))

private theorem upperLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : r≤logScaled a) (hb : r^2≤logScaled b) (j : ℕ) :
    r^(2*j+1)≤logScaled (upperLogPower a b j) := by
  induction j with
  | zero => simpa [upperLogPower] using ha
  | succ j ih =>
    rw [upperLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (mul_le_mul ih hb (by positivity) (by positivity)).trans (scaledCeilMul _ _)

private theorem logTerm_floor (a b : ℕ) (hb : 0<b) :
    logScaled (2*a/b)≤2*logScaled a/b := by
  calc
    _ ≤ (((2*a:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (2*a) b hb) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem logTerm_ceil (m a b : ℕ) (hb : 0<b) :
    (m:ℝ)*logScaled a/b≤logScaled (ceilDiv (m*a) b) := by
  calc
    _ = (((m*a:ℕ):ℝ)/b)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (m*a) b hb) logScale_real_pos.le

def normalizedLogBoundsWithTerms (n a b : ℕ) : ℕ × ℕ :=
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let loSq := lo*lo/logScale
  let hiSq := ceilDiv (hi*hi) logScale
  (∑ j ∈ Finset.range n, 2*lowerLogPower lo loSq j/(2*j+1),
   (∑ j ∈ Finset.range n, ceilDiv (2*upperLogPower hi hiSq j) (2*j+1))+
           ceilDiv (9*upperLogPower hi hiSq n) 4)

theorem normalizedLogBoundsWithTerms_sound (n a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBoundsWithTerms n a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBoundsWithTerms n a b).2 := by
  let r := ((a-b:ℕ):ℝ)/((a+b:ℕ):ℝ)
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let ls := lo*lo/logScale
  let us := ceilDiv (hi*hi) logScale
  have hab_pos : 0<a+b := by omega
  have hr : 0≤r := by dsimp [r]; positivity
  have hA : (a:ℝ)≤2*(b:ℝ) := by exact_mod_cast hab
  have hB : (0:ℝ)<b := by exact_mod_cast hb
  have hA₀ : 0<(a:ℝ) := by exact_mod_cast (hb.trans_le hba)
  have hr₃ : r≤1/3 := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add,div_le_iff₀ (add_pos hA₀ hB)]
    linarith only [hA]
  have hr₁ : r<1 := hr₃.trans_lt (by norm_num)
  have hratio : (1+r)/(1-r)=(a:ℝ)/b := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add]
    field_simp [hB.ne']
    <;> ring
  have hlo : logScaled lo≤r := scaledFloor _ _ hab_pos
  have hhi : r≤logScaled hi := scaledCeil _ _ hab_pos
  have hls : logScaled ls≤r^2 := by
    rw [pow_two]
    exact (scaledFloorMul lo lo).trans (mul_le_mul hlo hlo (by positivity) hr)
  have hus : r^2≤logScaled us := by
    rw [pow_two]
    exact (mul_le_mul hhi hhi hr (by positivity)).trans (scaledCeilMul hi hi)
  have hLo (j : ℕ) : logScaled (2*lowerLogPower lo ls j/(2*j+1))≤
      2*(r^(2*j+1))/((2*j+1:ℕ):ℝ) := by
    exact (logTerm_floor _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lowerLogPower_sound hr hlo hls j)
        (by norm_num)) (by positivity))
  have hHi (j : ℕ) : 2*(r^(2*j+1))/((2*j+1:ℕ):ℝ)≤
      logScaled (ceilDiv (2*upperLogPower hi us j) (2*j+1)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus j) (by norm_num)) (by positivity)).trans ?_
    exact logTerm_ceil 2 _ _ (by omega)
  have hmainder : 2*(r^(2*n+1)/(1-r^2))≤logScaled (ceilDiv (9*upperLogPower hi us n) 4) := by
    have hrsq : r^2≤(1/3:ℝ)^2 := by gcongr
    have hn : 0<1-r^2 := by linarith only [hrsq]
    have hp : 0≤r^(2*n+1) := pow_nonneg hr _
    have hf : (2:ℝ)/(1-r^2)≤9/4 := by
      rw [div_le_iff₀ hn]
      linarith only [hrsq]
    have hrat : 2*(r^(2*n+1)/(1-r^2)) ≤ 9*r^(2*n+1)/4 := by
      calc
        _ = (2/(1-r^2))*r^(2*n+1) := by ring
        _ ≤ (9/4)*r^(2*n+1) := mul_le_mul_of_nonneg_right hf hp
        _ = _ := by ring
    refine hrat.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus n) (by norm_num)) (by norm_num)).trans ?_)
    exact logTerm_ceil 9 _ 4 (by decide)
  have C₁ := Real.sum_range_le_log_div hr hr₁ n
  have C₂ := Real.log_div_le_sum_range_add hr hr₁ n
  rw [hratio] at C₁ C₂
  have H₁ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hLo j
  have H₂ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hHi j
  simp only [logScaled,← Finset.sum_div,← Nat.cast_sum] at H₁ H₂
  push_cast at H₁ H₂
  have C (j : ℕ) : 2*r^(2*j+1)/(2*(j:ℝ)+1)=2*(r^(2*j+1)/(2*(j:ℝ)+1)) := by ring
  simp_rw [C,← Finset.mul_sum] at H₁ H₂
  constructor
  · change logScaled (∑ j ∈ Finset.range n,2*lowerLogPower lo ls j/(2*j+1))≤_
    simp only [logScaled,Nat.cast_sum]
    linarith only [H₁,C₁]
  · change _≤logScaled ((∑ j ∈ Finset.range n,ceilDiv (2*upperLogPower hi us j) (2*j+1))+
        ceilDiv (9*upperLogPower hi us n) 4)
    simp only [logScaled,Nat.cast_add,add_div,Nat.cast_sum] at hmainder ⊢
    linarith only [H₂,C₂,hmainder]

def normalizedLogBounds : ℕ → ℕ → ℕ × ℕ := normalizedLogBoundsWithTerms 22

theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab


end HlawkaSchatten.Threshold

end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure LogWitness where
  num : ℕ
  den : ℕ
  shift : ℤ

def LogWitness.rational (a : LogWitness) : ℚ := (a.num:ℚ)/a.den*(2:ℚ)^a.shift

def LogWitness.Valid (a : LogWitness) (x : ℚ) : Prop :=
  0<a.den ∧ a.den≤a.num ∧ a.num≤2*a.den ∧ x=a.rational

instance (a : LogWitness) (x : ℚ) : Decidable (a.Valid x) := by
  unfold LogWitness.Valid
  infer_instance

private def logTwoIntegerBounds : ℕ × ℕ :=
  (69314718055994530941721528616600,69314718055994530941797688462369)

private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel

def LogWitness.bounds (a : LogWitness) : ℤ × ℤ :=
  let l := normalizedLogBounds a.num a.den
  let base := logTwoIntegerBounds
  if 0≤a.shift then
    (l.1+a.shift*base.1,l.2+a.shift*base.2)
  else (l.1+a.shift*base.2,l.2+a.shift*base.1)

private theorem LogWitness.real_eq {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (x:ℝ)=(a.num:ℝ)/a.den*(2:ℝ)^a.shift := by
  rw [ha.2.2.2]
  simp [LogWitness.rational]

theorem LogWitness.real_pos {a : LogWitness} {x : ℚ} (ha : a.Valid x) : 0<(x:ℝ) := by
  rw [LogWitness.real_eq ha]
  have hn : 0<a.num := ha.1.trans_le ha.2.1
  have hn' : 0<(a.num:ℝ) := by exact_mod_cast hn
  have hd' : 0<(a.den:ℝ) := by exact_mod_cast ha.1
  exact mul_pos (div_pos hn' hd') (zpow_pos (by norm_num) _)

theorem LogWitness.sound {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (a.bounds.1:ℝ)/logScale≤Real.log (x:ℝ) ∧
      Real.log (x:ℝ)≤(a.bounds.2:ℝ)/logScale := by
  have hb := normalizedLogBounds_sound a.num a.den ha.1 ha.2.1 ha.2.2.1
  have ht := normalizedLogBounds_sound 2 1 (by decide) (by decide) (by decide)
  rw [exact_log_two_bounds] at ht
  norm_num at ht
  have hn : (0:ℝ)<a.num := by exact_mod_cast (ha.1.trans_le ha.2.1)
  have hd : (0:ℝ)<a.den := by exact_mod_cast ha.1
  rw [LogWitness.real_eq ha,Real.log_mul (div_pos hn hd).ne' (zpow_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.log_zpow]
  by_cases h : 0≤a.shift
  · rw [LogWitness.bounds,if_pos h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (0:ℝ)≤a.shift := by exact_mod_cast h
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonneg_left ht.1 hE),
      add_le_add hb.2 (mul_le_mul_of_nonneg_left ht.2 hE)⟩
  · rw [LogWitness.bounds,if_neg h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (a.shift:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonpos_left ht.2 hE),
      add_le_add hb.2 (mul_le_mul_of_nonpos_left ht.1 hE)⟩

private theorem scale_pos : (0:ℝ)<logScale := by norm_num [logScale]

theorem rational_rpow_upper {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (p:ℚ)*(a.bounds.2:ℚ)≤(b.bounds.1:ℚ)) :
    (x:ℝ)^(p:ℝ)≤(y:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (p:ℝ)*(a.bounds.2:ℝ)≤(b.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _) (LogWitness.real_pos hb)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((mul_le_mul_of_nonneg_left (LogWitness.sound ha).2 hp').trans hs).trans (LogWitness.sound hb).1

theorem rational_rpow_lower {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (b.bounds.2:ℚ)≤(p:ℚ)*(a.bounds.1:ℚ)) :
    (y:ℝ)≤(x:ℝ)^(p:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (b.bounds.2:ℝ)≤(p:ℝ)*(a.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (LogWitness.real_pos hb) (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((LogWitness.sound hb).2.trans hs).trans (mul_le_mul_of_nonneg_left (LogWitness.sound ha).1 hp')


end HlawkaSchatten.Threshold

end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure RatInterval where
  lo : ℚ
  hi : ℚ

def RatInterval.Contains (I : RatInterval) (x : ℝ) : Prop := (I.lo:ℝ)≤x ∧ x≤(I.hi:ℝ)


end HlawkaSchatten.Threshold

end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure PowerIntervalCertificate where
  values : RatInterval
  argumentLog : LogWitness
  lowerLog : LogWitness
  upperLog : LogWitness

def lowerPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then hi else lo
def upperPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then lo else hi

def PowerIntervalCertificate.Valid (c : PowerIntervalCertificate) (x lo hi : ℚ) : Prop :=
  if x=0 then c.values.lo≤0 ∧ 0≤c.values.hi
  else c.argumentLog.Valid x ∧ c.upperLog.Valid c.values.hi ∧
    upperPowerExponent x lo hi*(c.argumentLog.bounds.2:ℚ)≤(c.upperLog.bounds.1:ℚ) ∧
    (c.values.lo≤0 ∨ c.lowerLog.Valid c.values.lo ∧
      (c.lowerLog.bounds.2:ℚ)≤lowerPowerExponent x lo hi*(c.argumentLog.bounds.1:ℚ))

instance (c : PowerIntervalCertificate) (x lo hi : ℚ) : Decidable (c.Valid x lo hi) := by
  unfold PowerIntervalCertificate.Valid
  split <;> infer_instance

theorem PowerIntervalCertificate.sound {c : PowerIntervalCertificate} {x lo hi : ℚ}
    (hc : c.Valid x lo hi) (hlo : 0<lo) {q : ℝ} (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
    c.values.Contains ((x:ℝ)^q) := by
  have hLo : (0:ℝ)<lo := by exact_mod_cast hlo
  have hq := hLo.trans_le hl
  have hHi : (0:ℝ)<hi := hq.trans_le hh
  by_cases hzero : x=0
  · rw [PowerIntervalCertificate.Valid,if_pos hzero] at hc
    rw [hzero,Rat.cast_zero,Real.zero_rpow hq.ne']
    exact ⟨by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩
  rw [PowerIntervalCertificate.Valid,if_neg hzero] at hc
  obtain ⟨ha,hb,hhigh,hlow⟩ := hc
  have hpos := LogWitness.real_pos ha
  have hplo : 0≤lowerPowerExponent x lo hi := by
    unfold lowerPowerExponent
    split
    · exact_mod_cast hHi.le
    · exact hlo.le
  have hphi : 0≤upperPowerExponent x lo hi := by
    unfold upperPowerExponent
    split
    · exact hlo.le
    · exact_mod_cast hHi.le
  have hleft : (x:ℝ)^((lowerPowerExponent x lo hi):ℝ)≤(x:ℝ)^q := by
    unfold lowerPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hq.le hh
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hl
  have hright : (x:ℝ)^q≤(x:ℝ)^((upperPowerExponent x lo hi):ℝ) := by
    unfold upperPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hLo.le hl
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hh
  refine ⟨?_,hright.trans (rational_rpow_upper _ _ ha hb hphi hhigh)⟩
  rcases hlow with h | ⟨h,test⟩
  · exact (show (c.values.lo:ℝ)≤0 by exact_mod_cast h).trans (Real.rpow_nonneg hpos.le _)
  · exact (rational_rpow_lower _ _ ha h hplo test).trans hleft


end HlawkaSchatten.Threshold

end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logWitnessFor (x : ℚ) : LogWitness :=
  if x.num≤0 then ⟨1,1,0⟩ else
    let a := x.num.natAbs
    let b := x.den
    let k := (a.log2:ℤ)-(b.log2:ℤ)
    let numerator := a <<< (-k).toNat
    let denominator := b <<< k.toNat
    if numerator<denominator then ⟨2*numerator,denominator,k-1⟩
    else ⟨numerator,denominator,k⟩

def packedPowerScale : ℕ := 10^13

def powerIntervalFromScaled (x : ℚ) (data : ℕ × ℕ) : PowerIntervalCertificate :=
  let lower := (data.1:ℚ)/packedPowerScale
  let upper := (data.2:ℚ)/packedPowerScale
  ⟨⟨lower,upper⟩,logWitnessFor x,logWitnessFor lower,logWitnessFor upper⟩


end HlawkaSchatten.Threshold

end

section

open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def powerGridPoint (n : ℕ) (i : Fin (n+1)) : ℚ := 1+(i.val:ℚ)/n

structure PowerGrid (n : ℕ) where
  data : Fin (n+1) → ℕ × ℕ

def PowerGrid.cert {n : ℕ} (grid : PowerGrid n) (i : Fin (n+1)) : PowerIntervalCertificate :=
  powerIntervalFromScaled (powerGridPoint n i) (grid.data i)

def PowerGrid.Valid {n : ℕ} (grid : PowerGrid n) (lo hi : ℚ) : Prop :=
  (∀ i,(grid.cert i).Valid (powerGridPoint n i) lo hi) ∧
    0<(grid.cert (Fin.last n)).values.lo

instance {n : ℕ} (grid : PowerGrid n) (lo hi : ℚ) : Decidable (grid.Valid lo hi) := by
  unfold PowerGrid.Valid
  infer_instance

structure MantissaCell (n : ℕ) where
  base : LogWitness
  index : Fin n

def MantissaCell.mantissa {n : ℕ} (c : MantissaCell n) : ℚ := (c.base.num:ℚ)/c.base.den
def MantissaCell.left {n : ℕ} (c : MantissaCell n) : ℚ := powerGridPoint n c.index.castSucc
def MantissaCell.right {n : ℕ} (c : MantissaCell n) : ℚ := powerGridPoint n c.index.succ
def MantissaCell.fraction {n : ℕ} (c : MantissaCell n) : ℚ := (c.right-c.mantissa)/(c.right-c.left)

def MantissaCell.Valid {n : ℕ} (c : MantissaCell n) (x : ℚ) : Prop :=
  c.base.Valid x ∧ c.left≤c.mantissa ∧ c.mantissa≤c.right

instance {n : ℕ} (c : MantissaCell n) (x : ℚ) : Decidable (c.Valid x) := by
  unfold MantissaCell.Valid
  infer_instance

def mantissaCell (n : ℕ) (h : 0<n) (x : ℚ) : MantissaCell n :=
  let a := logWitnessFor x
  let j := (((a.num:ℚ)/a.den-1)*(n:ℚ)).floor.toNat
  ⟨a,⟨min (n-1) j,(Nat.min_le_left _ _).trans_lt (Nat.sub_lt h (by decide))⟩⟩

theorem PowerGrid.last_is_two {n : ℕ} (hn : 0<n) : powerGridPoint n (Fin.last n)=2 := by
  have hN : (0:ℚ)<n := by exact_mod_cast hn
  unfold powerGridPoint
  change 1+(n:ℚ)/n=2
  rw [div_self hN.ne']
  norm_num


end HlawkaSchatten.Threshold

end

section

namespace HlawkaSchatten.Threshold

open Set
set_option autoImplicit false

noncomputable def moment (q x : ℝ) : ℝ := |x| ^ q


end HlawkaSchatten.Threshold

end

section

open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

noncomputable def signedMoment (q t : ℝ) : ℝ :=
  if 0≤t then t^(q-1) else -(-t)^(q-1)

theorem signedMoment_mono {q : ℝ} (hq : 1≤q) : Monotone (signedMoment q) := by
  intro s t h
  unfold signedMoment
  have hp : 0≤q-1 := sub_nonneg.mpr hq
  by_cases hs : 0≤s
  · rw [if_pos hs,if_pos (hs.trans h)]
    exact Real.rpow_le_rpow hs h hp
  · by_cases ht : 0≤t
    · rw [if_neg hs,if_pos ht]
      exact (neg_nonpos.mpr (Real.rpow_nonneg (by linarith only [hs]) _)).trans
        (Real.rpow_nonneg ht _)
    · rw [if_neg hs,if_neg ht]
      exact neg_le_neg (Real.rpow_le_rpow (by linarith only [ht]) (by linarith only [h]) hp)

theorem hasDerivAt_moment {q : ℝ} (hq : 1<q) (t : ℝ) :
    HasDerivAt (moment q) (q*signedMoment q t) t := by
  have hv : q*signedMoment q t=q*|t|^(q-2)*t := by
    unfold signedMoment
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [if_neg (not_le.mpr ht),abs_of_neg ht,show q-1=q-2+1 by ring,
        Real.rpow_add_one (neg_ne_zero.mpr ht.ne)]
      ring
    · simp [Real.zero_rpow (sub_ne_zero.mpr hq.ne')]
    · rw [if_pos ht.le,abs_of_pos ht,show q-1=q-2+1 by ring,Real.rpow_add_one ht.ne']
      ring
  rw [hv]
  exact hasDerivAt_abs_rpow t hq


end HlawkaSchatten.Threshold

end

section

open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem rpow_sub_upper {q B x y : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hB : 0<B) (hx : B≤x) (hxy : x≤y) :
    y^(q-1)-x^(q-1)≤(q-1)*B^(q-2)*(y-x) := by
  let C := (q-1)*B^(q-2)
  let f := fun x : ℝ => C*x-x^(q-1)
  have hd {z : ℝ} (hz : 0<z) : HasDerivAt f (C-(q-1)*z^(q-2)) z := by
    have H := ((hasDerivAt_id z).const_mul C).sub
      (Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl hz.ne'))
    convert H using 1 <;> first | rfl |
      simp [Pi.sub_apply,id_eq,show q-1-1=q-2 by ring]
  have hm : MonotoneOn f (Ici B) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici B)
      (fun x h => (hd (hB.trans_le h)).continuousAt.continuousWithinAt)
      (fun x h => (hd (hB.trans_le (interior_subset h))).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    have hz' : B≤z := interior_subset hz
    rw [(hd (hB.trans_le hz')).deriv]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hB hz' (sub_nonpos.mpr hq₂)) (sub_nonneg.mpr hq.le))
  have H := hm hx (hx.trans hxy) hxy
  change C*x-x^(q-1)≤C*y-y^(q-1) at H
  linarith only [H]


end HlawkaSchatten.Threshold

end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem signedMoment_lipschitz_separated {q B x y : ℝ} (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (hs : (B≤x ∧ B≤y) ∨ (x≤ -B ∧ y≤ -B)) :
    |signedMoment q y-signedMoment q x|≤(q-1)*B^(q-2)*|y-x| := by
  have positive {x y : ℝ} (hx : B≤x) (hy : B≤y) :
      |y^(q-1)-x^(q-1)|≤(q-1)*B^(q-2)*|y-x| := by
    have he := sub_nonneg.mpr hq.le
    rcases le_total x y with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (hB.le.trans hx) h he)),
        abs_of_nonneg (sub_nonneg.mpr h)]
      exact rpow_sub_upper hq hq₂ hB hx h
    · rw [abs_sub_comm (y^(q-1)),abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (hB.le.trans hy) h he)),
        abs_sub_comm y x,abs_of_nonneg (sub_nonneg.mpr h)]
      exact rpow_sub_upper hq hq₂ hB hy h
  unfold signedMoment
  rcases hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [if_pos (hB.le.trans hy),if_pos (hB.le.trans hx)]
    exact positive hx hy
  · have hx₀ : ¬0≤x := not_le.mpr (hx.trans_lt (neg_lt_zero.mpr hB))
    have hy₀ : ¬0≤y := not_le.mpr (hy.trans_lt (neg_lt_zero.mpr hB))
    rw [if_neg hx₀,if_neg hy₀,neg_sub_neg]
    have H := positive (x:= -y) (y:= -x) (le_neg.mp hy) (le_neg.mp hx)
    convert H using 1 <;> first | rfl | ring


end HlawkaSchatten.Threshold

end

section

open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem moment_taylor_upper_smooth {q B x d : ℝ} (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (hs : (B≤x ∧ B≤x+d) ∨ (x≤ -B ∧ x+d≤ -B)) :
    moment q (x+d)≤moment q x+q*signedMoment q x*d+
      q*(q-1)/2*B^(q-2)*d^2 := by
  let C := (q-1)*B^(q-2)
  let α := q*signedMoment q x*d
  let β := q*C*d^2/2
  let f := fun t : ℝ => moment q x+α*t+β*t^2-moment q (x+d*t)
  have hC : 0≤C := mul_nonneg (sub_nonneg.mpr hq.le) (Real.rpow_nonneg hB.le _)
  have hq₀ := zero_lt_one.trans hq
  have hder (t : ℝ) : HasDerivAt f
      (q*C*d^2*t-q*d*(signedMoment q (x+d*t)-signedMoment q x)) t := by
    have H := ((hasDerivAt_id t).const_mul α).const_add (moment q x)
    have G := ((hasDerivAt_id t).pow 2).const_mul β
    have J : HasDerivAt (fun t : ℝ => x+d*t) d t := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul d).const_add x
    have K := (hasDerivAt_moment hq (x+d*t)).comp t J
    convert (H.add G).sub K using 1 <;> first | rfl |
      simp only [id_eq,show 2-1=1 by decide,pow_one,Nat.cast_ofNat,mul_one] <;>
      dsimp [α,β] <;> ring
  have hm : MonotoneOn f (Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hder t).continuousAt.continuousWithinAt)
      (fun t _ => (hder t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    obtain ⟨ht₀,ht₁⟩ : t∈Icc (0:ℝ) 1 := interior_subset ht
    have hRepr : x+d*t=(1-t)*x+t*(x+d) := by ring
    have hSep : (B≤x ∧ B≤x+d*t) ∨ (x≤ -B ∧ x+d*t≤ -B) := by
      rcases hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · left
        refine ⟨hx,?_⟩
        rw [hRepr]
        have A := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht₁)
        have B := mul_le_mul_of_nonneg_left hy ht₀
        linarith only [A,B]
      · right
        refine ⟨hx,?_⟩
        rw [hRepr]
        have A := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht₁)
        have B := mul_le_mul_of_nonneg_left hy ht₀
        linarith only [A,B]
    have H := signedMoment_lipschitz_separated hq hq₂ hB hSep
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg ht₀] at H
    let J := signedMoment q (x+d*t)-signedMoment q x
    have E : q*d*J≤q*C*d^2*t := by
      calc
        _ = q*(d*J) := by ring
        _ ≤ q*(|d| * |J|) := mul_le_mul_of_nonneg_left (by rw [←abs_mul]; exact le_abs_self _) hq₀.le
        _ ≤ q*(|d| * (C*(|d| * t))) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left H (abs_nonneg _)) hq₀.le
        _ = q*C*|d|^2*t := by ring
        _ = _ := by rw [sq_abs]
    rw [(hder t).deriv]
    exact sub_nonneg.mpr E
  have H := hm (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num) zero_le_one
  have HH : moment q (x+d)≤moment q x+α+β := by
    simpa only [f,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero,sub_self,
      mul_one,one_pow,sub_nonneg] using H
  dsimp [α,β,C] at HH
  linarith only [HH]


end HlawkaSchatten.Threshold

end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem rpow_quadratic_upper {q a x : ℝ} (hq : 1<q) (hq₂ : q≤2) (ha : 0<a) (hax : a≤x) :
    x^q≤a^q*(1+q*(x/a-1)+(q*(q-1)/2)*(x/a-1)^2) := by
  have hx : 0≤x := ha.le.trans hax
  have H := moment_taylor_upper_smooth (q:=q) (B:=a) (x:=a) (d:=x-a)
    hq hq₂ ha (Or.inl ⟨le_rfl,by linarith only [hax]⟩)
  rw [show a+(x-a)=x by ring] at H
  simp only [moment,abs_of_nonneg hx,abs_of_pos ha,signedMoment,if_pos ha.le] at H
  rw [Real.rpow_sub ha q 1,Real.rpow_sub ha q 2,Real.rpow_one,Real.rpow_two] at H
  convert H using 1
  field_simp [ha.ne'] <;> ring

def supportPowerUpper {n : ℕ} (grid : PowerGrid n) (c : MantissaCell n) (q : ℚ) : ℚ :=
  let d := c.mantissa/c.left-1
  (grid.cert c.index.castSucc).values.hi*(1+q*d+q*(q-1)/2*d^2)*
    (grid.cert (Fin.last n)).values.lo ^ c.base.shift

/-- The table gives one power at the left endpoint of the mantissa cell.
    A quadratic upper Taylor bound handles every interior support value. -/
theorem supportPowerUpper_sound {n : ℕ} {grid : PowerGrid n} {x q : ℚ}
    (hn : 0 < n) (hq : 1<q) (hq₂ : q≤2) (hg : grid.Valid q q)
    (c : MantissaCell n) (hc : c.Valid x) (hk : c.base.shift≤0) :
    (x:ℝ)^(q:ℝ)≤(supportPowerUpper grid c q : ℝ) := by
  have hq' : (1:ℝ)<q := by exact_mod_cast hq
  have hq₂' : (q:ℝ)≤2 := by exact_mod_cast hq₂
  have hq₀ : 0<q := zero_lt_one.trans hq
  have ha : 0<(c.left:ℝ) := by
    unfold MantissaCell.left powerGridPoint
    push_cast
    positivity
  have hax : (c.left:ℝ)≤(c.mantissa:ℝ) := by exact_mod_cast hc.2.1
  have hx : (x:ℝ)=(c.mantissa:ℝ)*(2:ℝ)^c.base.shift := by
    rw [hc.1.2.2.2]
    simp [LogWitness.rational,MantissaCell.mantissa]
  have hExp : ((2:ℝ)^c.base.shift)^(q:ℝ)=(2^(q:ℝ))^c.base.shift := by
    rw [←Real.rpow_intCast_mul (by norm_num : (0:ℝ)≤2),mul_comm,
      Real.rpow_mul (by norm_num),Real.rpow_intCast]
  have hA := PowerIntervalCertificate.sound (hg.1 c.index.castSucc) hq₀
    (le_rfl : (q:ℝ)≤q) (le_rfl : (q:ℝ)≤q)
  have hb := PowerIntervalCertificate.sound (hg.1 (Fin.last n)) hq₀
    (le_rfl : (q:ℝ)≤q) (le_rfl : (q:ℝ)≤q)
  rw [PowerGrid.last_is_two hn] at hb
  let B : ℝ := ((grid.cert (Fin.last n)).values.lo : ℝ)
  have hB : 0<B := by
    change (0:ℝ)<((grid.cert (Fin.last n)).values.lo:ℝ)
    exact_mod_cast hg.2
  have h₂ : (0:ℝ)<2^(q:ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hScale : (2^(q:ℝ))^c.base.shift≤B^c.base.shift := by
    let k := -c.base.shift
    have hPow : B^k≤(2^(q:ℝ))^k := zpow_le_zpow_left₀ (neg_nonneg.mpr hk) hB.le (by simpa using hb.1)
    calc
      _ = ((2^(q:ℝ))^k)⁻¹ := by rw [←zpow_neg]; simp [k]
      _ ≤ (B^k)⁻¹ := (inv_le_inv₀ (zpow_pos h₂ _) (zpow_pos hB _)).mpr hPow
      _ = _ := by rw [←zpow_neg]; simp [k]
  have hd : 0≤(c.mantissa:ℝ)/(c.left:ℝ)-1 :=
    sub_nonneg.mpr ((le_div_iff₀ ha).mpr (by simpa using hax))
  have hpoly : 0≤1+(q:ℝ)*((c.mantissa:ℝ)/(c.left:ℝ)-1)+
      (q:ℝ)*(q-1)/2*((c.mantissa:ℝ)/(c.left:ℝ)-1)^2 := by positivity
  have hUpper := (rpow_quadratic_upper hq' hq₂' ha hax).trans
    (mul_le_mul_of_nonneg_right hA.2 hpoly)
  rw [hx,Real.mul_rpow (ha.le.trans hax) (zpow_nonneg (by norm_num) _),hExp]
  unfold supportPowerUpper
  push_cast
  exact mul_le_mul hUpper hScale (zpow_nonneg h₂.le _)
    (mul_nonneg (Real.rpow_nonneg ha.le _ |>.trans hA.2) hpoly)


end HlawkaSchatten.MiddlePrimal

end

section

/- Portions adapted from the accepted Prove2Me proofs e2a20870, 936285f6, 5be64096 and 80c17568 (Apache-2.0). -/
/- Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa,
bwdaugherty and Yuxuan Xu. All new numerical implications are checked below. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The coordinate `p`-norm is nonnegative. -/
theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- The coordinate `p`-norm agrees with the `PiLp` norm. -/
theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]

/-- The `p`-norm of zero is zero. -/
@[simp]
theorem lpNorm_zero {p : ℝ} (hp : 0 < p) : lpNorm p (0 : ι → E) = 0 := by
  simp [lpNorm, hp.ne']

/-- The `p`-norm is invariant under negation. -/
@[simp]
theorem lpNorm_neg (p : ℝ) (x : ι → E) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm]

/-- Minkowski's inequality for the coordinate `p`-norm. -/
theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)

/-- Each coordinate norm is at most the `p`-norm. -/
theorem norm_apply_le_lpNorm {p : ℝ} (hp : 1 ≤ p) (x : ι → E) (i : ι) :
    ‖x i‖ ≤ lpNorm p x := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_eq_piLp hp0]
  exact PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) x) i

/-- Raising the `p`-norm to the `p`-th power recovers the sum of `p`-th powers. -/
theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x ^ p = ∑ i, ‖x i‖ ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm vanishes iff the vector is zero. -/
theorem lpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hs : (∑ i, ‖x i‖ ^ p) = 0 := by
      rw [← lpNorm_rpow hp x, h, Real.zero_rpow hp.ne']
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)).mp hs
    funext i
    exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg (x i)) hp.ne').mp
      (hi i (Finset.mem_univ i)))
  · rintro rfl
    exact lpNorm_zero hp

/-- A nonzero vector has strictly positive `p`-norm. -/
theorem lpNorm_pos {p : ℝ} (hp : 0 < p) {x : ι → E} (hx : x ≠ 0) :
    0 < lpNorm p x :=
  lt_of_le_of_ne (lpNorm_nonneg p x) (Ne.symm ((lpNorm_eq_zero_iff hp x).not.mpr hx))

/-- The `p`-norm of a constant vector. -/
theorem lpNorm_const {p : ℝ} (hp : 0 < p) (x : E) :
    lpNorm p (fun _ : ι ↦ x) = (Fintype.card ι : ℝ) ^ (1 / p) * ‖x‖ := by
  unfold lpNorm
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm scales homogeneously. -/
theorem lpNorm_smul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (c : ℝ) (x : ι → E) : lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The coordinate `p`-norm is convex for `p ≥ 1`. -/
theorem convexOn_lpNorm [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNorm p : (ι → E) → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  have hp0 := zero_lt_one.trans_le hp
  simpa only [lpNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]
    using lpNorm_add hp (a • x) (b • y)

/-- The coordinate `p`-norm is continuous. -/
theorem continuous_lpNorm {p : ℝ} (hp : 0 < p) :
    Continuous (lpNorm p : (ι → E) → ℝ) := by
  exact (continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).norm.rpow_const (fun _ ↦ Or.inr hp.le)).rpow_const
      (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- The `p`-norm is at most `n^(1/p) * M` when each coordinate norm is at most `M`. -/
theorem lpNorm_le_card_root_mul {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    (x : ι → E) (hx : ∀ i, ‖x i‖ ≤ M) :
    lpNorm p x ≤ (Fintype.card ι : ℝ) ^ (1 / p) * M := by
  have hsum : (∑ i, ‖x i‖ ^ p) ≤ (Fintype.card ι : ℝ) * M ^ p := by
    calc
      _ ≤ ∑ _ : ι, M ^ p :=
        Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hx i) hp.le
      _ = _ := by simp
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hM _),
    ← Real.rpow_mul hM, mul_one_div_cancel hp.ne', Real.rpow_one] at h
  exact h

/-- The `p`-norm of real coordinates equals the `p`-norm of their complex embeddings. -/
theorem lpNorm_ofReal (p : ℝ) (x : ι → ℝ) :
    lpNorm p (fun i ↦ (x i : ℂ)) = lpNorm p x := by
  simp [lpNorm]

/-- Appending zero coordinates does not change the `p`-norm. -/
theorem lpNorm_fin_append_zero {p : ℝ} (hp : 0 < p) {n : ℕ}
    (x : Fin n → E) (m : ℕ) :
    lpNorm p (Fin.append x (0 : Fin m → E)) = lpNorm p x := by
  simp [lpNorm, Fin.sum_univ_add, hp.ne']

/-- A Hlawka constant in dimension `n` is also admissible in every lower dimension. -/
theorem hasHlawkaConstant_fin_of_le {p C : ℝ} (hp : 0 < p)
    {m n : ℕ} (hn : m ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin m → E) → ℝ) C := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  intro x y z
  have h := hC (Fin.append x (0 : Fin k → E))
    (Fin.append y (0 : Fin k → E)) (Fin.append z (0 : Fin k → E))
  have hadd (u v : Fin m → E) :
      Fin.append u (0 : Fin k → E) + Fin.append v (0 : Fin k → E) =
        Fin.append (u + v) (0 : Fin k → E) := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_fin_append_zero hp] using h

/-- A Hlawka constant in dimension `n ≥ 3` is admissible in dimension 3. -/
theorem hasHlawkaConstant_fin_three_of_ge {p C : ℝ} (hp : 0 < p)
    {n : ℕ} (hn : 3 ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → E) → ℝ) C :=
  hasHlawkaConstant_fin_of_le hp hn hC

/-- The `p`-norm is invariant under coordinate permutation. -/
theorem lpNorm_comp_equiv {κ : Type*} [Fintype κ]
    (p : ℝ) (x : κ → E) (e : ι ≃ κ) : lpNorm p (x ∘ e) = lpNorm p x := by
  unfold lpNorm
  congr 1
  exact e.sum_comp (fun i ↦ ‖x i‖ ^ p)

/-- The `p`-norm restricted to a subtype equals the full norm when unsupported entries vanish. -/
theorem lpNorm_subtype {p : ℝ} (hp : 0 < p) (x : ι → E)
    (P : ι → Prop) [DecidablePred P] (hx : ∀ i, ¬P i → x i = 0) :
    lpNorm p (fun i : Subtype P ↦ x i.1) = lpNorm p x := by
  unfold lpNorm
  congr 1
  have hzero : (∑ i : {i : ι // ¬P i}, ‖x i.1‖ ^ p) = 0 := by
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hx i.1 i.2, hp.ne']
  rw [← Fintype.sum_subtype_add_sum_subtype P (fun i ↦ ‖x i‖ ^ p), hzero, add_zero]

/-- A Hlawka constant in dimension 3 lifts to any index type of cardinality at most 3. -/
theorem hasHlawkaConstant_of_card_le_three {p C : ℝ} (hp : 0 < p)
    (hcard : Fintype.card ι ≤ 3)
    (hC : HasHlawkaConstant (lpNorm p : (Fin 3 → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (ι → E) → ℝ) C := by
  let e := (Fintype.equivFin ι).symm
  have hf := hasHlawkaConstant_fin_of_le hp hcard hC
  intro x y z
  have h := hf (x ∘ e) (y ∘ e) (z ∘ e)
  have hadd (u v : ι → E) : u ∘ e + v ∘ e = (u + v) ∘ e := rfl
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_comp_equiv] using h

/-- The pair deficit is nonneg for `p ≥ 1` by Minkowski. -/
theorem pairGap_nonneg {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    0 ≤ pairGap (lpNorm p) x y := sub_nonneg.mpr (lpNorm_add hp x y)

/-- The sum of pair deficits is nonneg for `p ≥ 1`. -/
theorem pairGapSum_nonneg {p : ℝ} (hp : 1 ≤ p) (x y z : ι → E) :
    0 ≤ pairGapSum (lpNorm p) x y z :=
  add_nonneg (add_nonneg (pairGap_nonneg hp x y) (pairGap_nonneg hp x z))
    (pairGap_nonneg hp y z)

end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
theorem sum3 (f : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ l, f l = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring
theorem lpNorm_eq3 (p : ℝ) (x : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : lpNorm p x = (|x i| ^ p + |x j| ^ p + |x k| ^ p) ^ (1/p) := by
  unfold lpNorm
  rw [sum3 (fun l ↦ ‖x l‖ ^ p) hij hik hjk]
  simp [Real.norm_eq_abs]
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
theorem le_rpow_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (m k : ℕ) (hk : 0 < k)
    (h : X ^ k ≤ x ^ m) : X ≤ x ^ ((m : ℝ) / k) := by
  rcases le_or_gt X 0 with hX | hX
  · exact hX.trans (Real.rpow_nonneg hx _)
  · have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
      rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
    rw [e]
    calc X = (X ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hX.le hk.ne').symm
      _ ≤ (x ^ m) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
theorem rpow_le_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (hX : 0 ≤ X) (m k : ℕ) (hk : 0 < k)
    (h : x ^ m ≤ X ^ k) : x ^ ((m : ℝ) / k) ≤ X := by
  have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
    rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
  rw [e]
  calc (x ^ m) ^ ((k : ℝ)⁻¹) ≤ (X ^ k) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = X := Real.pow_rpow_inv_natCast hX hk.ne'
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

theorem norm_support {ι : Type*} [Fintype ι] {p q : ℝ}
    (hpq : p.HolderConjugate q) (w x : ι → ℝ)
    (hw : (∑ i, |w i| ^ q) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  have h := Real.inner_le_Lp_mul_Lq Finset.univ w x hpq.symm
  have hq : 0 ≤ 1/q := hpq.symm.one_div_nonneg
  have hr := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg (w i)) q) hw hq
  rw [Real.one_rpow] at hr
  have hn := lpNorm_nonneg p x
  have hm := mul_le_mul_of_nonneg_right hr hn
  simpa only [lpNorm, Real.norm_eq_abs, one_mul] using h.trans hm

theorem power12over11_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^12 ≤ y^11) : x^(12/11 : ℝ) ≤ y := by
  have hr := Real.rpow_le_rpow (pow_nonneg hx 12) h (by norm_num : (0 : ℝ) ≤ 1/11)
  rw [← Real.rpow_natCast x 12, ← Real.rpow_natCast y 11,
    ← Real.rpow_mul hx, ← Real.rpow_mul hy] at hr
  norm_num at hr ⊢
  exact hr

theorem norm_support12 (w v x : Fin 3 → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hp : ∀ i, |w i|^12 ≤ (v i)^11)
    (hs : (∑ i, v i) ≤ 1) : (∑ i, w i*x i) ≤ lpNorm 12 x := by
  apply norm_support (q := 12/11)
    (Real.holderConjugate_iff.mpr (by norm_num))
  exact (Finset.sum_le_sum fun i _ => power12over11_upper (abs_nonneg _) (hv i) (hp i)).trans hs

theorem power_ratio_upper {x y : ℝ} (m n : ℕ) (hn : 0 < n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^m ≤ y^n) :
    x^((m : ℝ)/(n : ℝ)) ≤ y := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := Real.rpow_le_rpow (pow_nonneg hx m) h (one_div_nonneg.mpr hn0.le)
  rw [← Real.rpow_natCast x m, ← Real.rpow_natCast y n,
    ← Real.rpow_mul hx, ← Real.rpow_mul hy,
    mul_one_div_cancel hn0.ne', Real.rpow_one] at hr
  simpa only [div_eq_mul_inv, one_div, one_mul] using hr

theorem norm_support_interval {p b : ℝ} (hp : 1 < p) (hb : 1 < b)
    (hpb : p ≤ b) (w x : Fin 3 → ℝ)
    (hw1 : ∀ i, |w i| ≤ 1)
    (hw : (∑ i, |w i|^(b/(b-1))) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  have hqp : b/(b-1) ≤ p/(p-1) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have hq0 : 0 ≤ b/(b-1) := div_nonneg (by linarith) (by linarith)
  apply norm_support (q := p/(p-1))
    ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl)
  apply le_trans _ hw
  exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
    (abs_nonneg _) (hw1 i) hq0 hqp

theorem norm_support_interval_cert {p b : ℝ} (m n : ℕ) (hn : 0 < n)
    (hp : 1 < p) (hb : 1 < b) (hpb : p ≤ b)
    (hconj : b/(b-1) = (m : ℝ)/(n : ℝ))
    (w v x : Fin 3 → ℝ) (hw1 : ∀ i, |w i| ≤ 1) (hv : ∀ i, 0 ≤ v i)
    (hpowers : ∀ i, |w i|^m ≤ (v i)^n) (hs : (∑ i, v i) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  apply norm_support_interval hp hb hpb w x hw1
  rw [hconj]
  exact (Finset.sum_le_sum fun i _ =>
    power_ratio_upper m n hn (abs_nonneg _) (hv i) (hpowers i)).trans hs

end HlawkaSchatten.DiagonalCutoff12


set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6




theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
theorem pair0 (X : Fin 3 → Fin 3 → ℝ) : pair X 0 = X 1+X 2 := by
  rw [pair,total_eq];abel
theorem pair1 (X : Fin 3 → Fin 3 → ℝ) : pair X 1 = X 0+X 2 := by
  rw [pair,total_eq];abel
theorem pair2 (X : Fin 3 → Fin 3 → ℝ) : pair X 2 = X 0+X 1 := by
  rw [pair,total_eq];abel


theorem oriented_frame {p q k d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (h : RelativeOrientedData p q k d X) : Frame p k (3*q) d X := by
  constructor
  · simpa [Fin.sum_univ_three] using h.sum
  · simpa [total_eq] using h.norm_le_total
  · simpa [total_eq] using h.total_one
  · simpa [total_eq] using h.total_cap.le
  · intro i;fin_cases i
    · simpa [pair0] using h.main0
    · simpa [pair1] using h.main1
    · simpa [pair2] using h.main2
  · intro i h';fin_cases i
    · simpa [pair0] using h.max0 h'
    · simpa [pair1] using h.max1 h'
    · simpa [pair2] using h.max2 h'
  · simpa [total_eq,Fin.sum_univ_three,pair0,pair1,pair2] using h.linear_failure

theorem total_relabel (e : Equiv.Perm (Fin 3)) (X : Fin 3 → Fin 3 → ℝ) :
    total (relabel e X) = total X ∘ e := by
  ext h
  simp only [total,Finset.sum_apply,relabel,Function.comp_apply]
  exact Equiv.sum_comp e (fun j => X j (e h))

theorem pair_relabel (e : Equiv.Perm (Fin 3)) (X : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    pair (relabel e X) i = pair X (e i) ∘ e := by
  ext h
  simp [pair,total_relabel,relabel]

theorem frame_relabel {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (h : Frame p k A d X) (e : Equiv.Perm (Fin 3)) : Frame p k A d (relabel e X) := by
  have hr (j : Fin 3) : lpNorm p (relabel e X j) = lpNorm p (X (e j)) :=
    lpNorm_comp_equiv p (X (e j)) e
  have ht : lpNorm p (total (relabel e X)) = lpNorm p (total X) := by
    rw [total_relabel,lpNorm_comp_equiv]
  have hp (i : Fin 3) : lpNorm p (pair (relabel e X) i) = lpNorm p (pair X (e i)) := by
    rw [pair_relabel,lpNorm_comp_equiv]
  constructor
  · simp_rw [hr];rw [Equiv.sum_comp e (fun j => lpNorm p (X j))];exact h.sum
  · intro j;rw [hr,ht];exact h.row_total (e j)
  · rw [ht];exact h.total_one
  · rw [ht];exact h.total_cap
  · intro i;rw [hp,pair_relabel];exact h.main (e i)
  · intro i j;rw [pair_relabel];exact h.maximal (e i) (e j)
  · simp_rw [ht,hp];rw [Equiv.sum_comp e (fun i => lpNorm p (pair X i))];exact h.linear_failure

theorem frame_box_of_base {p k A d ell u v w rho : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      -u ≤ X 0 0 ∧ X 0 0 ≤ -ell ∧ v ≤ X 0 1 ∧ X 0 1 ≤ w)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) :
    ∀ j i, if j=i then -u ≤ X j i ∧ X j i ≤ -ell else v ≤ X j i ∧ X j i ≤ w := by
  have permuted (e : Equiv.Perm (Fin 3)) :
      -u ≤ X (e 0) (e 0) ∧ X (e 0) (e 0) ≤ -ell ∧
      v ≤ X (e 0) (e 1) ∧ X (e 0) (e 1) ≤ w := by
    apply base (relabel e X) (frame_relabel hX e)
    · intro i j hij
      rw [pair_relabel]
      exact hsign (e i) (e j) (e.injective.ne hij)
    · intro i j hij
      rw [pair_relabel]
      exact hratio (e i) (e j) (e.injective.ne hij)
  have h0 := permuted (Equiv.refl (Fin 3))
  have h01 := permuted (Equiv.swap (0 : Fin 3) 1)
  have h02 := permuted (Equiv.swap (0 : Fin 3) 2)
  have h12 := permuted (Equiv.swap (1 : Fin 3) 2)
  have h120 := permuted ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1))
  have h201 := permuted ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2))
  norm_num [Equiv.swap_apply_def] at h0 h01 h02 h12 h120 h201
  intro j i
  fin_cases j <;> fin_cases i <;> simp only [ite_true,ite_false]
  · exact ⟨h0.1,h0.2.1⟩
  · exact h0.2.2
  · exact h12.2.2
  · exact h01.2.2
  · exact ⟨h01.1,h01.2.1⟩
  · exact h120.2.2
  · exact h201.2.2
  · exact h02.2.2
  · exact ⟨h02.1,h02.2.1⟩

theorem frame_ratio_of_base {p k A d rho R : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      pair X 0 1 ≤ R*pair X 0 0)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ R*pair X i i := by
  have permuted (e : Equiv.Perm (Fin 3)) :
      pair X (e 0) (e 1) ≤ R*pair X (e 0) (e 0) := by
    have hh := base (relabel e X) (frame_relabel hX e)
      (fun i j hij => by rw [pair_relabel];exact hsign (e i) (e j) (e.injective.ne hij))
      (fun i j hij => by rw [pair_relabel];exact hratio (e i) (e j) (e.injective.ne hij))
    simpa only [pair_relabel,Function.comp_apply] using hh
  have h0 := permuted (Equiv.refl (Fin 3))
  have h01 := permuted (Equiv.swap (0 : Fin 3) 1)
  have h02 := permuted (Equiv.swap (0 : Fin 3) 2)
  have h12 := permuted (Equiv.swap (1 : Fin 3) 2)
  have h120 := permuted ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1))
  have h201 := permuted ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2))
  norm_num [Equiv.swap_apply_def] at h0 h01 h02 h12 h120 h201
  intro i j hij
  rw [abs_of_nonneg (hsign i j hij)]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals first | exact h0 | exact h01 | exact h02 | exact h12 | exact h120 | exact h201

end HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6


theorem pair_eq_of_distinct (X : Fin 3 → Fin 3 → ℝ) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : pair X i = X j+X l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
  all_goals first
    | exact pair0 X
    | exact (pair0 X).trans (add_comm _ _)
    | exact pair1 X
    | exact (pair1 X).trans (add_comm _ _)
    | exact pair2 X
    | exact (pair2 X).trans (add_comm _ _)

theorem frame_linear_data {p k A d : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : Frame p k A d X) :
    LinearData k A d X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · exact h.main
  · exact h.maximal
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure

theorem linear_data_bounds {k A d T : ℝ} {X : Fin 3 → Fin 3 → ℝ} {N P : Fin 3 → ℝ}
    (h : LinearData k A d X N P T) (hA : A ≤ 3) :
    (∀ j i, -3 ≤ X j i ∧ X j i ≤ 3) ∧
    (∀ j, -3 ≤ N j ∧ N j ≤ 3) ∧ (∀ i, -3 ≤ P i ∧ P i ≤ 3) ∧ (-3 ≤ T ∧ T ≤ 3) := by
  have hN (j : Fin 3) : 0 ≤ N j ∧ N j ≤ 3 := by
    refine ⟨h.Nnonneg j,?_⟩
    exact ((h.Ntotal j).trans h.Tcap).trans hA
  refine ⟨?_,?_,?_,?_⟩
  · intro j i;have hc := h.coord j i;have hn := hN j;constructor <;> linarith
  · intro j;have hn := hN j;constructor <;> linarith
  · intro i;have hn := hN i;have ht := h.Ptriangle i
    have hz := h.Pnonneg i;constructor <;> linarith
  · constructor <;> linarith only [h.Tone,h.Tcap,hA]

theorem positive_pair_majorant {p a rho alpha : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (halpha : 0 ≤ alpha)
    (hc1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hc2 : 1+2*rho^a ≤ (1+2*alpha*rho)^a)
    (X : Fin 3 → Fin 3 → ℝ)
    (hm : ∀ i, 0 ≤ pair X i i)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i)
    (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    lpNorm p (pair X i) ≤ pair X i i+alpha*(pair X i j+pair X i l) := by
  rw [HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p _ hij hil hjl]
  have hh := signed_majorant hp ha hap hrho hrho1 halpha hc1 hc2 (hm i)
    (hratio i j hij) (hratio i l hil)
  simpa only [abs_of_nonneg (hsign i j hij),abs_of_nonneg (hsign i l hil)] using hh

theorem frame_weaken {p k A d k' A' d' : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (h : Frame p k A d X) (hk : k' ≤ k) (hA : A ≤ A') (hd : d' ≤ d) :
    Frame p k' A' d' X := by
  have f := frame_linear_data hp X h
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  constructor
  · exact h.sum
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap.trans hA
  · intro i
    exact (mul_le_mul_of_nonneg_right hd (lpNorm_nonneg p (pair X i))).trans (h.main i)
  · exact h.maximal
  · have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
    linarith only [hh,h.linear_failure]

end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem raw_linear_data {p k A : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : RawFrame p k A X) :
    RawLinearData k A X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure

theorem raw_linear_data_bounds {k A T : ℝ} {X : Fin 3 → Fin 3 → ℝ} {N P : Fin 3 → ℝ}
    (h : RawLinearData k A X N P T) (hA : A ≤ 3) :
    (∀ j i, -3 ≤ X j i ∧ X j i ≤ 3) ∧
    (∀ j, -3 ≤ N j ∧ N j ≤ 3) ∧ (∀ i, -3 ≤ P i ∧ P i ≤ 3) ∧ (-3 ≤ T ∧ T ≤ 3) := by
  have hN (j : Fin 3) : 0 ≤ N j ∧ N j ≤ 3 := by
    refine ⟨h.Nnonneg j,?_⟩
    exact ((h.Ntotal j).trans h.Tcap).trans hA
  refine ⟨?_,?_,?_,?_⟩
  · intro j i;have hc := h.coord j i;have hn := hN j;constructor <;> linarith
  · intro j;have hn := hN j;constructor <;> linarith
  · intro i;have hn := hN i;have ht := h.Ptriangle i
    have hz := h.Pnonneg i;constructor <;> linarith
  · constructor <;> linarith only [h.Tone,h.Tcap,hA]



theorem abs_signValue (b : Bool) : |signValue b|=1 := by
  cases b <;> norm_num [signValue]

theorem abs_signedPair (X : Fin 3 → Fin 3 → ℝ) (signs : Fin 3 → Fin 3 → Bool) (i h : Fin 3) :
    |signedPair X signs i h|=|pair X i h| := by
  simp [signedPair,abs_mul,abs_signValue]

theorem chart_majorant {p k A d a rho alpha beta : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hcorner1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hcorner2 : 1+2*rho^a ≤ (1+(alpha+beta)*rho)^a)
    (X : Fin 3 → Fin 3 → ℝ) (orders : Fin 3 → Fin 3 → Fin 3)
    (signs : Fin 3 → Fin 3 → Bool) (hX : OrderedChart p k A d X orders signs)
    (i : Fin 3)
    (hratio : signedPair X signs i (orders i 1) ≤ rho*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0)+
      alpha*signedPair X signs i (orders i 1)+beta*signedPair X signs i (orders i 2) := by
  obtain ⟨h2,h21,h10⟩ := hX.ordered i
  have h1 : 0 ≤ signedPair X signs i (orders i 1) := h2.trans h21
  have h0 : 0 ≤ signedPair X signs i (orders i 0) := h1.trans h10
  have hh := ordered_majorant (M := signedPair X signs i (orders i 0))
    (u := signedPair X signs i (orders i 1)) (v := signedPair X signs i (orders i 2)) hp ha hap hrho hrho1 halpha hbeta hcorner1 hcorner2 h0
    (by simpa only [abs_of_nonneg h1,abs_of_nonneg h2] using h21)
    (by simpa only [abs_of_nonneg h1] using hratio)
  have he := HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p (pair X i)
    (i := orders i 0) (j := orders i 1) (k := orders i 2)
    ((hX.permutation i).1.ne (by decide)) ((hX.permutation i).1.ne (by decide))
    ((hX.permutation i).1.ne (by decide))
  rw [he]
  calc
    _ ≤ signedPair X signs i (orders i 0)+alpha*|signedPair X signs i (orders i 1)|+
        beta*|signedPair X signs i (orders i 2)| := by
      simpa only [abs_signedPair] using hh
    _ = _ := by rw [abs_of_nonneg h1,abs_of_nonneg h2]

end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff4

theorem rational_powers_le (a b c d m n : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : a^m*d^n ≤ c^n*b^m) :
    ((a : ℝ)/b)^m ≤ ((c : ℝ)/d)^n := by
  rw [div_pow,div_pow]
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply (div_le_div_iff₀ (pow_pos hb' m) (pow_pos hd' n)).mpr
  exact_mod_cast h

theorem rectangle_budgets {a lo hi c alpha pl ph : ℝ}
    (hl : lo^a ≤ pl) (hh : hi^a ≤ ph)
    (h00 : 1+2*pl ≤ (c+2*alpha*lo)^a)
    (h10 : 1+ph+pl ≤ (c+alpha*(hi+lo))^a)
    (h11 : 1+2*ph ≤ (c+2*alpha*hi)^a) :
    1+2*lo^a ≤ (c+2*alpha*lo)^a ∧
    1+hi^a+lo^a ≤ (c+alpha*(hi+lo))^a ∧
    1+2*hi^a ≤ (c+2*alpha*hi)^a := by
  constructor
  · linarith only [hl,h00]
  constructor
  · linarith only [hl,hh,h10]
  · linarith only [hh,h11]

theorem sum_two_bounds {x y X Y z : ℝ} (hx : x ≤ X) (hy : y ≤ Y)
    (hz : X+2*Y ≤ z) : x+2*y ≤ z := by
  linarith only [hx,hy,hz]

theorem three_bounds {x X : ℝ} (hx : x ≤ X) (hX : 3*X ≤ 1) : x+x+x ≤ 1 := by
  linarith only [hx,hX]

end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
theorem hlawkaDeficit_eq (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x y z =
      K * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
  unfold hlawkaDeficit pairGapSum pairGap tripleGap
  ring
end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalFailureBundle.Failure
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
section Deficit
variable {ι : Type*} [Fintype ι]

theorem hlawkaDeficit_eq (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x y z =
      K * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
  unfold hlawkaDeficit pairGapSum pairGap tripleGap
  ring

theorem hlawkaDeficit_swap_left (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K y x z = hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, add_comm, add_left_comm, add_assoc]

theorem hlawkaDeficit_swap_right (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x z y = hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, add_comm, add_left_comm, add_assoc]

theorem hlawkaDeficit_smul {p : ℝ} (hp : 0 < p) (K c : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K (c • x) (c • y) (c • z) = |c| * hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, ← smul_add, lpNorm_smul hp]
  ring

theorem scalarEnvelopeRoot_lt_one {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q < 1) :
    scalarEnvelopeRoot p q < 1 := by
  have hpow : q ^ p < 1 := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow hq hq1 hp
  have hbase : 0 ≤ (1 + q ^ p) / 2 := by positivity
  have hroot := Real.rpow_lt_rpow hbase (show (1 + q ^ p) / 2 < 1 by linarith)
    (one_div_pos.mpr hp)
  simpa only [Real.one_rpow, scalarEnvelopeRoot] using hroot

theorem scalarEnvelope_denominator_pos {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q < 1) :
    0 < 2 * (1 - scalarEnvelopeRoot p q) := by
  have h := scalarEnvelopeRoot_lt_one hp hq hq1
  linarith

theorem failure_ne_zero {p K : ℝ} (hp : 1 ≤ p) (hK : 1 ≤ K)
    (x y z : ι → ℝ) (hf : hlawkaDeficit p K x y z < 0) :
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
  have hfirst (u v w : ι → ℝ) (h : hlawkaDeficit p K u v w < 0) : u ≠ 0 := by
    intro hu
    subst u
    simp only [hlawkaDeficit, lpNorm_zero (zero_lt_one.trans_le hp), zero_add] at h
    have ht := lpNorm_add hp v w
    have hm := mul_nonneg (sub_nonneg.mpr hK)
      (show 0 ≤ lpNorm p v + lpNorm p w - lpNorm p (v + w) by linarith)
    nlinarith
  refine ⟨hfirst x y z hf, hfirst y x z ?_, hfirst z x y ?_⟩
  · rwa [hlawkaDeficit_swap_left]
  · rwa [hlawkaDeficit_swap_left, hlawkaDeficit_swap_right]

theorem normalized_failure_total_lt_one {p K : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) : lpNorm p (x + y + z) < 1 := by
  rw [hlawkaDeficit_eq, tripleGap, hS] at hf
  have hprod := mul_nonneg hK (pairGapSum_nonneg hp x y z)
  linarith

theorem normalized_failure_ratio_lt_envelope {p K : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) :
    K < scalarEnvelope p (lpNorm p (x + y + z)) := by
  have hp0 := zero_lt_one.trans hp
  have hn := failure_ne_zero hp.le hK x y z hf
  have hq0 := lpNorm_nonneg p (x + y + z)
  have hq1 := normalized_failure_total_lt_one hp.le (by linarith) x y z hS hf
  have hP := normalized_pair_sum_le hp x y z hn.1 hn.2.1 hn.2.2 hS
  have hden := scalarEnvelope_denominator_pos hp0 hq0 hq1
  have hgap : 2 * (1 - scalarEnvelopeRoot p (lpNorm p (x + y + z))) ≤
      pairGapSum (lpNorm p) x y z := by
    dsimp only [pairGapSum, pairGap]
    linarith
  have hgap0 : 0 < pairGapSum (lpNorm p) x y z := hden.trans_le hgap
  have hR : K < (1 - lpNorm p (x + y + z)) / pairGapSum (lpNorm p) x y z := by
    rw [lt_div_iff₀ hgap0]
    rw [hlawkaDeficit_eq, tripleGap, hS] at hf
    linarith
  exact hR.trans_le (div_le_div_of_nonneg_left (by linarith) hden hgap)

/-- The envelope hypothesis at `q` confines the normalized total below `q`. -/
theorem normalized_failure_total_lt_q {p K q : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (hq0 : 0 < q) (hq1 : q < 1) (henvelope : scalarEnvelope p q < K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) :
    lpNorm p (x + y + z) < q := by
  have hT1 := normalized_failure_total_lt_one hp.le (by linarith) x y z hS hf
  have henv := normalized_failure_ratio_lt_envelope hp hK x y z hS hf
  by_contra hn
  have hle : q ≤ lpNorm p (x + y + z) := le_of_not_gt hn
  have hm := antitoneOn_scalarEnvelope hp.le
    (show q ∈ Set.Ico 0 1 from ⟨hq0.le, hq1⟩)
    (show lpNorm p (x + y + z) ∈ Set.Ico 0 1 from ⟨lpNorm_nonneg p _, hT1⟩) hle
  linarith

end Deficit

/-- Scaled normalization: singleton norms sum to 3, each at most the total,
and the total is below `3q`. -/
theorem scaled_failure {p K q : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (hq0 : 0 < q) (hq1 : q < 1) (henvelope : scalarEnvelope p q < K)
    (x y z : Fin 3 → ℝ) (hf : hlawkaDeficit p K x y z < 0) :
    ∃ x y z : Fin 3 → ℝ, hlawkaDeficit p K x y z < 0 ∧
      lpNorm p x + lpNorm p y + lpNorm p z = 3 ∧
      lpNorm p x ≤ lpNorm p (x + y + z) ∧
      lpNorm p y ≤ lpNorm p (x + y + z) ∧
      lpNorm p z ≤ lpNorm p (x + y + z) ∧
      lpNorm p (x + y + z) < 3 * q := by
  have hp0 : 0 < p := by linarith
  obtain ⟨x, y, z, hf, hS, hxT, hyT, hzT⟩ := exists_normalized_failure hp0 hK x y z hf
  have hT := normalized_failure_total_lt_q hp hK hq0 hq1 henvelope x y z hS hf
  have h3 : |(3 : ℝ)| = 3 := abs_of_pos (by norm_num)
  have hsum : (3 : ℝ) • x + (3 : ℝ) • y + (3 : ℝ) • z = (3 : ℝ) • (x + y + z) := by
    rw [smul_add, smul_add]
  refine ⟨(3 : ℝ) • x, (3 : ℝ) • y, (3 : ℝ) • z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlawkaDeficit_smul hp0, h3]
    linarith
  · rw [lpNorm_smul hp0, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, h3]
    linarith


end HlawkaSchatten.DiagonalFailureBundle.Failure
namespace HlawkaSchatten.DiagonalFailureBundle
theorem orient_add (e : Equiv.Perm (Fin 3)) (s x y : Fin 3 → ℝ) :
    orient e s (x + y) = orient e s x + orient e s y := by
  ext i
  exact mul_add _ _ _
theorem lpNorm_orient (p : ℝ) (e : Equiv.Perm (Fin 3)) (s x : Fin 3 → ℝ)
    (hs : ∀ i, |s i| = 1) : lpNorm p (orient e s x) = lpNorm p x := by
  calc
    _ = lpNorm p (x ∘ e) := by simp [lpNorm, orient, hs, Real.norm_eq_abs]
    _ = _ := lpNorm_comp_equiv p x e
theorem hlawkaDeficit_orient (p K : ℝ) (e : Equiv.Perm (Fin 3)) (s x y z : Fin 3 → ℝ)
    (hs : ∀ i, |s i| = 1) :
    hlawkaDeficit p K (orient e s x) (orient e s y) (orient e s z) =
      hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, ← orient_add, lpNorm_orient p e s _ hs]
end HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff8
theorem norm_le_three_root_max {p : ℝ} (hp : 0 < p) (x : Fin 3 → ℝ)
    (i : Fin 3) (hi : ∀ j, |x j| ≤ |x i|) :
    lpNorm p x ≤ (3 : ℝ) ^ (1 / p) * |x i| := by
  have hsum : (∑ j, |x j| ^ p) ≤ 3 * |x i| ^ p := by
    calc
      _ ≤ ∑ _ : Fin 3, |x i| ^ p :=
        Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hi j) hp.le
      _ = _ := by simp
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg (x i)), mul_one_div_cancel hp.ne', Real.rpow_one] at h
  simpa only [lpNorm, Real.norm_eq_abs] using h
end HlawkaSchatten.DiagonalCutoff8
namespace HlawkaSchatten.DiagonalRealBundle
theorem exists_ordered_indices (a : Fin 3 → ℝ) :
    ∃ j k l : Fin 3, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ a k ≤ a l ∧ a l ≤ a j := by
  by_cases h01 : a 0 ≤ a 1
  · by_cases h12 : a 1 ≤ a 2
    · exact ⟨2, 0, 1, by decide, by decide, by decide, h01, h12⟩
    · by_cases h02 : a 0 ≤ a 2
      · exact ⟨1, 0, 2, by decide, by decide, by decide, h02, le_of_not_ge h12⟩
      · exact ⟨1, 2, 0, by decide, by decide, by decide, le_of_not_ge h02, h01⟩
  · by_cases h02 : a 0 ≤ a 2
    · exact ⟨2, 1, 0, by decide, by decide, by decide, le_of_not_ge h01, h02⟩
    · by_cases h12 : a 1 ≤ a 2
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h12, le_of_not_ge h02⟩
      · exact ⟨0, 2, 1, by decide, by decide, by decide, le_of_not_ge h12, le_of_not_ge h01⟩
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff4

theorem exists_raw_failure {p q k : ℝ} (hp : 1 < p)
    (hq0 : 0 < q) (hq1 : q < 1) (hk : 1 ≤ k)
    (hlinear : k < cyclicConstant p) (henvelope : scalarEnvelope p q < cyclicConstant p)
    (x y z : Fin 3 → ℝ) (hf : hlawkaDeficit p (cyclicConstant p) x y z < 0) :
    ∃ X : Fin 3 → Fin 3 → ℝ, RawFrame p k (3*q) X ∧
      tripleDeficit p (cyclicConstant p) X < 0 := by
  obtain ⟨x,y,z,hf,hS,hxT,hyT,hzT,hTq⟩ :=
    Failure.scaled_failure hp (by linarith) hq0 (by linarith) henvelope x y z hf
  have hG0 := pairGapSum_nonneg hp.le x y z
  have hG : k*pairGapSum (lpNorm p) x y z+lpNorm p (x+y+z) < 3 := by
    have h := hf
    rw [hlawkaDeficit_eq,tripleGap,hS] at h
    have hmul := mul_le_mul_of_nonneg_right hlinear.le hG0
    linarith
  have hfail : lpNorm p (x+y+z)-k*(lpNorm p (y+z)+lpNorm p (x+z)+lpNorm p (x+y)) ≤ 3-6*k := by
    dsimp only [pairGapSum,pairGap] at hG
    nlinarith only [hG,congrArg (fun s : ℝ => k*s) hS]
  refine ⟨![x,y,z],?_,?_⟩
  · constructor
    · simpa [Fin.sum_univ_three] using hS
    · intro i
      fin_cases i
      · simpa [total_eq] using hxT
      · simpa [total_eq] using hyT
      · simpa [total_eq] using hzT
    · simp [total_eq]
      linarith only [hxT,hyT,hzT,hS]
    · simpa [total_eq] using hTq.le
    · simpa [total_eq,pair0,pair1,pair2,Fin.sum_univ_three] using hfail
  · exact hf

theorem signedPair_choose (X : Fin 3 → Fin 3 → ℝ) (i h : Fin 3) :
    signedPair X (fun i h => decide (0 ≤ pair X i h)) i h = |pair X i h| := by
  by_cases hh : 0 ≤ pair X i h
  · simp [signedPair,signValue,hh,abs_of_nonneg hh]
  · simp [signedPair,signValue,hh,abs_of_neg (lt_of_not_ge hh)]

theorem exists_ordered_chart {p k A d : ℝ} (hp : 0 < p) (hd : 0 ≤ d)
    (hdroot : d*(3 : ℝ)^(1/p) ≤ 1)
    (X : Fin 3 → Fin 3 → ℝ) (hX : RawFrame p k A X) :
    ∃ orders signs, OrderedChart p k A d X orders signs := by
  classical
  have hsort (i : Fin 3) : ∃ o : Fin 3 → Fin 3, Function.Bijective o ∧
      |pair X i (o 2)| ≤ |pair X i (o 1)| ∧ |pair X i (o 1)| ≤ |pair X i (o 0)| := by
    obtain ⟨j,k,l,hjk,hjl,hkl,hlo,hhi⟩ := exists_ordered_indices (fun h => |pair X i h|)
    let o : Fin 3 → Fin 3 := ![j,l,k]
    have hinj : Function.Injective o := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [o,Ne.symm hjk,Ne.symm hjl,Ne.symm hkl]
    exact ⟨o,hinj.bijective_of_finite,hlo,hhi⟩
  choose orders hperm hsmall hbig using hsort
  let signs : Fin 3 → Fin 3 → Bool := fun i h => decide (0 ≤ pair X i h)
  refine ⟨orders,signs,hX,hperm,?_,?_⟩
  · intro i
    have hmax (h : Fin 3) : |pair X i h| ≤ |pair X i (orders i 0)| := by
      obtain ⟨j,rfl⟩ := (hperm i).2 h
      fin_cases j
      · exact le_rfl
      · exact hbig i
      · exact (hsmall i).trans (hbig i)
    have hn := HlawkaSchatten.DiagonalCutoff8.norm_le_three_root_max hp (pair X i) (orders i 0) hmax
    have h1 := mul_le_mul_of_nonneg_left hn hd
    have h2 := mul_le_mul_of_nonneg_right hdroot (abs_nonneg (pair X i (orders i 0)))
    change d*lpNorm p (pair X i) ≤ signedPair X (fun i h => decide (0 ≤ pair X i h)) i (orders i 0)
    rw [signedPair_choose]
    nlinarith only [h1,h2]
  · intro i
    simp only [signs,signedPair_choose]
    exact ⟨abs_nonneg _,hsmall i,hbig i⟩

def transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun j h => signValue (s h)*X (r j) (c h)

theorem total_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) :
    total (transform r c s X) = fun h => signValue (s h)*total X (c h) := by
  ext h
  simp only [total,Finset.sum_apply,transform,← Finset.mul_sum]
  rw [Equiv.sum_comp r (fun j => X j (c h))]

theorem pair_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    pair (transform r c s X) i = fun h => signValue (s h)*pair X (r i) (c h) := by
  ext h
  simp only [pair,Pi.sub_apply,total_transform,transform]
  ring

theorem norm_transform (p : ℝ) (c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (x : Fin 3 → ℝ) :
    lpNorm p (fun h => signValue (s h)*x (c h)) = lpNorm p x := by
  calc
    _ = lpNorm p (x ∘ c) := by simp [lpNorm, Real.norm_eq_abs, abs_mul, abs_signValue]
    _ = _ := lpNorm_comp_equiv p x c

theorem rawFrame_transform {p k A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hX : RawFrame p k A X) (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    RawFrame p k A (transform r c s X) := by
  have hr (j : Fin 3) : lpNorm p (transform r c s X j)=lpNorm p (X (r j)) := norm_transform p c s _
  have ht : lpNorm p (total (transform r c s X))=lpNorm p (total X) := by
    rw [total_transform,norm_transform]
  have hp (i : Fin 3) : lpNorm p (pair (transform r c s X) i)=lpNorm p (pair X (r i)) := by
    rw [pair_transform,norm_transform]
  constructor
  · simp_rw [hr]
    rw [Equiv.sum_comp r (fun j => lpNorm p (X j))]
    exact hX.sum
  · intro j; rw [hr,ht]; exact hX.row_total (r j)
  · rw [ht]; exact hX.total_one
  · rw [ht]; exact hX.total_cap
  · simp_rw [ht,hp]
    rw [Equiv.sum_comp r (fun j => lpNorm p (pair X j))]
    exact hX.linear_failure

theorem signValue_beq_mul (a b : Bool) : signValue (a==b)*signValue b=signValue a := by
  cases a <;> cases b <;> norm_num [signValue]

theorem signedPair_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) (signs : Fin 3 → Fin 3 → Bool) (i h : Fin 3) :
    signedPair (transform r c s X) (fun i h => signs (r i) (c h)==s h) i h =
      signedPair X signs (r i) (c h) := by
  simp only [signedPair,pair_transform]
  rw [← mul_assoc,signValue_beq_mul]

theorem orderedChart_transform {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hX : OrderedChart p k A d X orders signs)
    (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    OrderedChart p k A d (transform r c s X)
      (fun i h => c.symm (orders (r i) h)) (fun i h => signs (r i) (c h)==s h) := by
  constructor
  · exact rawFrame_transform hX.raw r c s
  · intro i; exact c.symm.bijective.comp (hX.permutation (r i))
  · intro i
    rw [signedPair_transform,c.apply_symm_apply,pair_transform,norm_transform]
    exact hX.main (r i)
  · intro i
    simp only [signedPair_transform,c.apply_symm_apply]
    exact hX.ordered (r i)


def permutation3 : Fin 6 → Equiv.Perm (Fin 3) := ![
  Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1,
  (Equiv.swap 1 2).trans (Equiv.swap 0 1),
  (Equiv.swap 0 1).trans (Equiv.swap 1 2), Equiv.swap 0 2]

theorem permutation_main_0 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=0) : o=![0,1,2] ∨ o=![0,2,1] := by
  revert o
  decide

theorem permutation_main_1 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=1) : o=![1,0,2] ∨ o=![1,2,0] := by
  revert o
  decide

theorem permutation_main_2 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=2) : o=![2,0,1] ∨ o=![2,1,0] := by
  revert o
  decide

theorem normalize_repeated_main (d : Fin 3 → Fin 3) (hd : ¬ Function.Injective d) :
    ∃ ri ci : Fin 6,
      (permutation3 ci).symm (d (permutation3 ri 0)) = 0 ∧
      (permutation3 ci).symm (d (permutation3 ri 1)) = 0 ∧
      ((permutation3 ci).symm (d (permutation3 ri 2)) = 0 ∨
        (permutation3 ci).symm (d (permutation3 ri 2)) = 1) := by
  revert d
  decide


end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
theorem chart_maximal {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hX : OrderedChart p k A d X orders signs) (i h : Fin 3) :
    |pair X i h| ≤ signedPair X signs i (orders i 0) := by
  obtain ⟨j,rfl⟩ := (hX.permutation i).2 h
  obtain ⟨h0,h1,h2⟩ := hX.ordered i
  rw [← abs_signedPair X signs i (orders i j)]
  fin_cases j
  · change |signedPair X signs i (orders i 0)| ≤ signedPair X signs i (orders i 0)
    rw [abs_of_nonneg ((h0.trans h1).trans h2)]
  · change |signedPair X signs i (orders i 1)| ≤ signedPair X signs i (orders i 0)
    rw [abs_of_nonneg (h0.trans h1)]
    exact h2
  · change |signedPair X signs i (orders i 2)| ≤ signedPair X signs i (orders i 0)
    rw [abs_of_nonneg h0]
    exact h1.trans h2
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4

theorem positive_chart_nonnegative {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3}
    (hX : OrderedChart p k A d X orders (fun _ _ => true)) :
    ∀ i h, 0 ≤ pair X i h := by
  intro i h
  obtain ⟨j,rfl⟩ := (hX.permutation i).2 h
  have hh := hX.ordered i
  simp only [signedPair,signValue,Bool.true_eq,if_true,one_mul] at hh
  fin_cases j
  · exact (hh.1.trans hh.2.1).trans hh.2.2
  · exact hh.1.trans hh.2.1
  · exact hh.1

theorem positive_chart_tailratio {p k A d rho : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3}
    (hX : OrderedChart p k A d X orders (fun _ _ => true))
    (hm : ∀ i, orders i 0=i)
    (hbig : ∀ i, pair X i (orders i 1) ≤ rho*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i := by
  intro i h hih
  rw [abs_of_nonneg (positive_chart_nonnegative hX i h)]
  obtain ⟨j,rfl⟩ := (hX.permutation i).2 h
  have hh := hX.ordered i
  simp only [signedPair,signValue,Bool.true_eq,if_true,one_mul] at hh
  fin_cases j
  · exact (hih (hm i).symm).elim
  · exact hbig i
  · exact hh.2.1.trans (hbig i)

theorem positive_chart_frame {p k k' A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3}
    (hX : OrderedChart p k A d X orders (fun _ _ => true))
    (hfine : RawFrame p k' A X) (hm : ∀ i, orders i 0=i) :
    Frame p k' A d X := by
  refine ⟨hfine.sum,hfine.row_total,hfine.total_one,hfine.total_cap,?_,?_,hfine.linear_failure⟩
  · intro i
    simpa only [signedPair,signValue,Bool.true_eq,if_true,one_mul,hm] using hX.main i
  · intro i h
    simpa only [signedPair,signValue,Bool.true_eq,if_true,one_mul,hm] using chart_maximal hX i h

theorem positive_tailratio_transform_back {rho : ℝ} (r : Equiv.Perm (Fin 3))
    (X : Fin 3 → Fin 3 → ℝ)
    (hh : ∀ i h, i ≠ h → |pair (transform r r (fun _ => true) X) i h| ≤
      rho*pair (transform r r (fun _ => true) X) i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i := by
  intro i h hih
  have hne : r.symm i ≠ r.symm h := fun he => hih (r.symm.injective he)
  have hh := hh (r.symm i) (r.symm h) hne
  simpa only [pair_transform,signValue,Bool.true_eq,if_true,one_mul,r.apply_symm_apply] using hh

theorem rawFrame_weaken_k {p k k' A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (hX : RawFrame p k A X) (hk : k' ≤ k) : RawFrame p k' A X := by
  have f := raw_linear_data hp X hX
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  refine ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap,?_⟩
  have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
  linarith only [hh,hX.linear_failure]

end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4

theorem first_main_root {p : ℝ} (hp : 4 ≤ p) :
    (37991/50000:ℝ)*(3:ℝ)^(1/p) ≤ 1 := by
  have hcap : (3:ℝ)^(1/4:ℝ) ≤ (50000/37991:ℝ) := by
    have h := rpow_le_of_pow_le (x := (3:ℝ)) (X := (50000/37991:ℝ))
      (by norm_num) (by norm_num) 1 4 (by norm_num) (by norm_num)
    simpa using h
  have hmono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) hp)
  nlinarith only [hcap,hmono]

end HlawkaSchatten.DiagonalCutoff4


namespace HlawkaSchatten.DiagonalCutoff12
theorem norm_cap_of_power_budget {p a U : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hU : 0 ≤ U) (b x : Fin 3 → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (hx : ∀ i, |x i| ≤ U*b i) (hbudget : (∑ i, (b i)^a) ≤ 1) :
    lpNorm p x ≤ U := by
  have hs : (∑ i, (b i)^p) ≤ 1 :=
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
      (hb0 i) (hb1 i) ha hap).trans hbudget
  have hsum : (∑ i, ‖x i‖^p) ≤ U^p := by
    calc
      _ ≤ ∑ i, U^p*(b i)^p := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs, ← Real.mul_rpow hU (hb0 i)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hx i) hp.le
      _ = U^p*(∑ i, (b i)^p) := by rw [Finset.mul_sum]
      _ ≤ U^p*1 := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hU p)
      _ = U^p := mul_one _
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [one_div, Real.rpow_rpow_inv hU hp.ne'] at h
  simpa only [lpNorm, one_div] using h
end HlawkaSchatten.DiagonalCutoff12
namespace HlawkaSchatten.DiagonalCutoff6
theorem norm_cap_power_sum {p a C : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hC : 0 < C) (x : Fin 3 → ℝ)
    (hx : ∀ i, |x i| ≤ C) (hbudget : (∑ i, |x i|^a) ≤ C^a) :
    lpNorm p x ≤ C := by
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget hp ha hap hC.le
    (fun i => |x i|/C) x
  · intro i; positivity
  · intro i; exact (div_le_one hC).mpr (hx i)
  · intro i; rw [mul_div_cancel₀ _ hC.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hC.le]
    rw [← Finset.sum_div]
    exact (div_le_one (Real.rpow_pos_of_pos hC a)).mpr hbudget
end HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4
abbrev Matrix3 := Fin 3 → Fin 3 → ℝ
noncomputable section
theorem raw_pair_positive {p k A : ℝ} (hp : 1 ≤ p) (hk : 1 < k) (hA : A < 3)
    (X : Matrix3) (h : RawFrame p k A X) (i : Fin 3) : 0 < lpNorm p (pair X i) := by
  let N (j : Fin 3) := lpNorm p (X j)
  let P (j : Fin 3) := lpNorm p (pair X j)
  let T := lpNorm p (total X)
  have hd : RawLinearData k A X N P T := raw_linear_data hp X h
  change 0 < P i
  by_contra! hz
  have hi : P i = 0 := le_antisymm hz (hd.Pnonneg i)
  have ht : T = N i := by linarith only [hd.Tpair i,hd.Ntotal i,hi]
  have hn : N i < 3 := lt_of_le_of_lt ((hd.Ntotal i).trans hd.Tcap) hA
  have htotal : P 0 + P 1 + P 2 ≤ 3+N i := by
    fin_cases i
    · change P 0 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 0
      linarith only [hd.sum,hi,hd.Ptriangle 1,hd.Ptriangle 2]
    · change P 1 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 1
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 2]
    · change P 2 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 2
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 1]
  have hcross := mul_le_mul_of_nonneg_left htotal (show 0 ≤ k by linarith only [hk])
  have hpos := mul_pos (sub_pos.mpr hk) (sub_pos.mpr hn)
  nlinarith only [hd.failure,ht,hcross,hpos]

theorem lpNorm_antitone_exponent_three {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (X : Fin 3 → ℝ) : lpNorm q X ≤ lpNorm p X := by
  by_cases hX : X = 0
  · simp [hX,lpNorm_zero (show 0 < p by linarith),lpNorm_zero (show 0 < q by linarith)]
  have hp₀ : 0 < p := by linarith
  have hN := lpNorm_pos hp₀ hX
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget (a := p)
    (hp₀.trans_le hpq) hp₀.le hpq hN.le (fun i => |X i| / lpNorm p X) X
  · intro i; positivity
  · intro i; apply (div_le_one hN).mpr
    simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm hp X i
  · intro i; rw [mul_div_cancel₀ _ hN.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hN.le, ← Finset.sum_div]
    rw [lpNorm_rpow hp₀]
    simp only [Real.norm_eq_abs]
    have hm : (∑ i : Fin 3, |X i| ^ p) ≠ 0 := by
      rw [← show lpNorm p X ^ p = ∑ i : Fin 3, |X i| ^ p by simpa [Real.norm_eq_abs] using lpNorm_rpow hp₀ X]
      positivity
    rw [div_self hm]

theorem signed_chart_pair_norm {p k A d : ℝ} {X : Matrix3}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (h : OrderedChart p k A d X orders signs) (j : Fin 3) :
    lpNorm p ![signedPair X signs j (orders j 0),signedPair X signs j (orders j 1),
      signedPair X signs j (orders j 2)] = lpNorm p (pair X j) := by
  let A0 := signedPair X signs j (orders j 0)
  let A1 := signedPair X signs j (orders j 1)
  let A2 := signedPair X signs j (orders j 2)
  change lpNorm p ![A0,A1,A2] = _
  have h01 : orders j 0 ≠ orders j 1 := fun e => (by decide : (0:Fin 3) ≠ 1) ((h.permutation j).1 e)
  have h02 : orders j 0 ≠ orders j 2 := fun e => (by decide : (0:Fin 3) ≠ 2) ((h.permutation j).1 e)
  have h12 : orders j 1 ≠ orders j 2 := fun e => (by decide : (1:Fin 3) ≠ 2) ((h.permutation j).1 e)
  rw [lpNorm_eq3 p (pair X j) h01 h02 h12]
  simp [lpNorm,Fin.sum_univ_three,Real.norm_eq_abs,A0,A1,A2,abs_signedPair]

theorem lpNorm_affine_rectangle {p a l u l' u' c b b' : ℝ} (ha : 1 ≤ a) (hap : a ≤ p)
    (hlu : l < u) (hlu' : l' < u')
    (hll : lpNorm a ![1,l,l'] ≤ c+b*l+b'*l') (hluC : lpNorm a ![1,l,u'] ≤ c+b*l+b'*u')
    (hul : lpNorm a ![1,u,l'] ≤ c+b*u+b'*l') (huu : lpNorm a ![1,u,u'] ≤ c+b*u+b'*u')
    {x y : ℝ} (hxL : l ≤ x) (hxU : x ≤ u) (hyL : l' ≤ y) (hyU : y ≤ u') :
    lpNorm p ![1,x,y] ≤ c+b*x+b'*y := by
  apply (lpNorm_antitone_exponent_three ha hap _).trans
  have hconv := convexOn_lpNorm (ι := Fin 3) (E := ℝ) ha
  have interpolate {f g : Fin 3 → ℝ} {r s rBound sBound : ℝ}
      (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s=1)
      (hf : lpNorm a f ≤ rBound) (hg : lpNorm a g ≤ sBound) :
      lpNorm a (r • f+s • g) ≤ r*rBound+s*sBound := by
    have hh := hconv.2 (Set.mem_univ f) (Set.mem_univ g) hr hs hrs
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hf hr) (mul_le_mul_of_nonneg_left hg hs))
  let t := (x-l)/(u-l)
  let s := (y-l')/(u'-l')
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxL) (sub_pos.mpr hlu).le
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hyL) (sub_pos.mpr hlu').le
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlu)).mpr (by linarith only [hxU])
  have hs1 : s ≤ 1 := (div_le_one (sub_pos.mpr hlu')).mpr (by linarith only [hyU])
  have htt : (1-t)*l+t*u=x := by
    dsimp [t]; field_simp [sub_ne_zero.mpr hlu.ne']; ring
  have hss : (1-s)*l'+s*u'=y := by
    dsimp [s]; field_simp [sub_ne_zero.mpr hlu'.ne']; ring
  have hY (z : ℝ) : (1-s) • ![1,z,l']+s • ![1,z,u'] = ![1,z,y] := by
    ext i
    fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply, hss] <;> ring
  have hX : (1-t) • ![1,l,y]+t • ![1,u,y] = ![1,x,y] := by
    ext i
    fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply, htt] <;> ring
  have hL : lpNorm a ![1,l,y] ≤ c+b*l+b'*y := by
    have h := interpolate (sub_nonneg.mpr hs1) hs0 (by ring : 1-s+s=1) hll hluC
    rw [hY] at h
    calc
      _ ≤ _ := h
      _ = _ := by rw [← hss]; ring
  have hU : lpNorm a ![1,u,y] ≤ c+b*u+b'*y := by
    have h := interpolate (sub_nonneg.mpr hs1) hs0 (by ring : 1-s+s=1) hul huu
    rw [hY] at h
    calc
      _ ≤ _ := h
      _ = _ := by rw [← hss]; ring
  have h := interpolate (sub_nonneg.mpr ht1) ht0 (by ring : 1-t+t=1) hL hU
  rw [hX] at h
  calc
    _ ≤ _ := h
    _ = _ := by rw [← htt]; ring

theorem chart_rectangle_cap {p k A d a l u l' u' c b b' : ℝ}
    (ha : 1 ≤ a) (hap : a ≤ p) (hlu : l < u) (hlu' : l' < u')
    (hll : lpNorm a ![1,l,l'] ≤ c+b*l+b'*l') (hluC : lpNorm a ![1,l,u'] ≤ c+b*l+b'*u')
    (hul : lpNorm a ![1,u,l'] ≤ c+b*u+b'*l') (huu : lpNorm a ![1,u,u'] ≤ c+b*u+b'*u')
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hm : 0 < signedPair X signs i (orders i 0))
    (hZ : l*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hZZ : signedPair X signs i (orders i 1) ≤ u*signedPair X signs i (orders i 0))
    (hW : l'*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hWW : signedPair X signs i (orders i 2) ≤ u'*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ c*signedPair X signs i (orders i 0)+
      b*signedPair X signs i (orders i 1)+b'*signedPair X signs i (orders i 2) := by
  let M := signedPair X signs i (orders i 0)
  let U := signedPair X signs i (orders i 1)
  let V := signedPair X signs i (orders i 2)
  have hM : 0 < M := hm
  have h : lpNorm p ![1,U/M,V/M] ≤ c+b*(U/M)+b'*(V/M) :=
    lpNorm_affine_rectangle ha hap hlu hlu' hll hluC hul huu
      ((le_div_iff₀ hM).mpr hZ) ((div_le_iff₀ hM).mpr hZZ)
      ((le_div_iff₀ hM).mpr hW) ((div_le_iff₀ hM).mpr hWW)
  have hs : M • ![1,U/M,V/M] = ![M,U,V] := by
    ext j
    fin_cases j <;> simp [Pi.smul_apply, mul_div_cancel₀, hM.ne']
  change lpNorm p (pair X i) ≤ c*M+b*U+b'*V
  rw [← signed_chart_pair_norm hx i]
  change lpNorm p ![M,U,V] ≤ c*M+b*U+b'*V
  rw [← hs, lpNorm_smul (by linarith only [ha,hap] : 0 < p), abs_of_pos hM]
  calc
    _ ≤ M*(c+b*(U/M)+b'*(V/M)) := mul_le_mul_of_nonneg_left h hM.le
    _ = _ := by field_simp [hM.ne'] <;> ring

end
end HlawkaSchatten.DiagonalCutoff4

end

section

open scoped BigOperators
open HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

structure SupportCertificate (n : ℕ) where
  weights : Fin 3 → ℚ
  cells : Fin 3 → MantissaCell n
  powers : Fin 3 → ℚ

def SupportCertificate.Valid {n : ℕ} (s : SupportCertificate n) (grid : PowerGrid n)
    (q : ℚ) : Prop :=
  (∀ i, |s.weights i| ≤ 1 ∧
    ((s.weights i = 0 ∧ s.powers i = 0) ∨
      ((s.cells i).Valid |s.weights i| ∧ (s.cells i).base.shift ≤ 0 ∧
        supportPowerUpper grid (s.cells i) q ≤ s.powers i))) ∧
  (∑ i,s.powers i) ≤ 1

instance {n : ℕ} (s : SupportCertificate n) (grid : PowerGrid n) (q : ℚ) :
    Decidable (s.Valid grid q) := by
  unfold SupportCertificate.Valid
  infer_instance

theorem SupportCertificate.sound {n : ℕ} {grid : PowerGrid n} {b q : ℚ}
    (hn : 0<n) (hb : 1<b) (hq : 1<q) (hq₂ : q≤2) (hCoeff : b/(b-1)=q)
    (hg : grid.Valid q q) (s : SupportCertificate n) (hs : s.Valid grid q)
    {p : ℝ} (hp : 1<p) (hpb : p≤b) (x : Fin 3 → ℝ) :
    (∑ i,(s.weights i:ℝ)*x i)≤lpNorm p x := by
  have hb' : (1:ℝ)<b := by exact_mod_cast hb
  have hq' : (0:ℝ)<q := by exact_mod_cast zero_lt_one.trans hq
  have hord : (b:ℝ)/((b:ℝ)-1)=(q:ℝ) := by exact_mod_cast hCoeff
  apply DiagonalCutoff12.norm_support_interval hp hb' hpb (fun i => (s.weights i:ℝ)) x
  · intro i
    exact_mod_cast (hs.1 i).1
  rw [hord]
  have H (i : Fin 3) : |(s.weights i:ℝ)|^(q:ℝ)≤(s.powers i:ℝ) := by
    rcases (hs.1 i).2 with hz | h
    · simp only [hz.1,hz.2,Rat.cast_zero,abs_zero,Real.zero_rpow hq'.ne']
      exact le_rfl
    · have U := supportPowerUpper_sound hn hq hq₂ hg (s.cells i) h.1 h.2.1
      rw [Rat.cast_abs] at U
      exact U.trans (by exact_mod_cast h.2.2)
  exact (Finset.sum_le_sum fun i _ => H i).trans (by exact_mod_cast hs.2)

def packedSupportCertificate {n : ℕ} (grid : PowerGrid n) (hn : 0<n) (q : ℚ)
    (coefficients : Fin 3 → ℤ) : SupportCertificate n :=
  let w (i : Fin 3) := (coefficients i:ℚ)/100000000
  let c (i : Fin 3) := mantissaCell n hn |w i|
  ⟨w,c,fun i => if w i=0 then 0 else supportPowerUpper grid (c i) q⟩


end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

abbrev FrameForm := Fin 16 → ℚ

noncomputable def dotForm (f : FrameForm) (z : Fin 16 → ℝ) : ℝ := ∑ i,(f i:ℝ)*z i

def unitForm (i : Fin 16) : FrameForm := fun j => if j=i then 1 else 0

def coordinateIndex (i j : Fin 3) : Fin 16 := ⟨3*i.val+j.val,by omega⟩
def rowIndex (i : Fin 3) : Fin 16 := ⟨9+i.val,by omega⟩
def pairIndex (i : Fin 3) : Fin 16 := ⟨12+i.val,by omega⟩

def coordForm (i j : Fin 3) : FrameForm := unitForm (coordinateIndex i j)
def rowForm (i : Fin 3) : FrameForm := unitForm (rowIndex i)
def pairNormForm (i : Fin 3) : FrameForm := unitForm (pairIndex i)
def totalNormForm : FrameForm := unitForm 15
def totalForm (j : Fin 3) : FrameForm := coordForm 0 j + coordForm 1 j + coordForm 2 j
def pairCoordForm (i j : Fin 3) : FrameForm := totalForm j-coordForm i j
def signedPairForm (s : Fin 3 → Fin 3 → Bool) (i j : Fin 3) : FrameForm :=
  fun k => (if s i j then 1 else -1)*pairCoordForm i j k

noncomputable def chartPoint (p : ℝ) (X : Matrix3) : Fin 16 → ℝ := ![
  X 0 0, X 0 1, X 0 2, X 1 0, X 1 1, X 1 2, X 2 0, X 2 1, X 2 2,
  lpNorm p (X 0), lpNorm p (X 1), lpNorm p (X 2),
  lpNorm p (pair X 0), lpNorm p (pair X 1), lpNorm p (pair X 2), lpNorm p (total X)]

@[simp] theorem dot_unit (i : Fin 16) (z : Fin 16 → ℝ) : dotForm (unitForm i) z=z i := by
  simp only [dotForm,unitForm,apply_ite (fun r : ℚ => (r:ℝ)),Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

@[simp] theorem dot_add (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a+b) z=dotForm a z+dotForm b z := by
  simp only [dotForm,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]

@[simp] theorem dot_sub (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a-b) z=dotForm a z-dotForm b z := by
  simp only [dotForm,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]

@[simp] theorem dot_neg (a : FrameForm) (z : Fin 16 → ℝ) : dotForm (-a) z= -dotForm a z := by
  simp only [dotForm,Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

@[simp] theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]

@[simp] theorem dot_zero (z : Fin 16 → ℝ) : dotForm 0 z=0 := by simp [dotForm]

@[simp] theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem dot_row (p : ℝ) (X : Matrix3) (i : Fin 3) :
    dotForm (rowForm i) (chartPoint p X)=lpNorm p (X i) := by
  rw [rowForm,dot_unit]
  fin_cases i <;> rfl

@[simp] theorem dot_pairNorm (p : ℝ) (X : Matrix3) (i : Fin 3) :
    dotForm (pairNormForm i) (chartPoint p X)=lpNorm p (pair X i) := by
  rw [pairNormForm,dot_unit]
  fin_cases i <;> rfl

@[simp] theorem dot_totalNorm (p : ℝ) (X : Matrix3) :
    dotForm totalNormForm (chartPoint p X)=lpNorm p (total X) := by
  rw [totalNormForm,dot_unit]; rfl

@[simp] theorem dot_total (p : ℝ) (X : Matrix3) (j : Fin 3) :
    dotForm (totalForm j) (chartPoint p X)=total X j := by
  simp only [totalForm,dot_add,dot_coord,total_eq,Pi.add_apply]

@[simp] theorem dot_pairCoord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (pairCoordForm i j) (chartPoint p X)=pair X i j := by
  simp only [pairCoordForm,dot_sub,dot_total,dot_coord,pair,Pi.sub_apply]

@[simp] theorem dot_signedPair (p : ℝ) (X : Matrix3) (s : Fin 3 → Fin 3 → Bool) (i j : Fin 3) :
    dotForm (signedPairForm s i j) (chartPoint p X)=signedPair X s i j := by
  unfold signedPairForm
  rw [dot_mul_const,dot_pairCoord]
  cases h : s i j <;> simp [h,signedPair,signValue]

def asRow (c : FrameForm) (bound : ℚ := 0) : Row 16 := ⟨c,bound⟩

@[simp] theorem asRow_eval (c : FrameForm) (d : ℚ) (z : Fin 16 → ℝ) :
    (asRow c d).eval z=dotForm c z := rfl

@[simp] theorem asRow_bound (c : FrameForm) (d : ℚ) : (asRow c d).bound=d := rfl

theorem chartPoint_bounded {p k A : ℝ} (hp : 1≤p) {X : Matrix3} (hX : RawFrame p k A X)
    (hA : A≤3) (i : Fin 16) : |chartPoint p X i|≤(3:ℝ) := by
  have H := raw_linear_data_bounds (raw_linear_data hp X hX) hA
  apply abs_le.mpr
  fin_cases i
  · exact H.1 0 0
  · exact H.1 0 1
  · exact H.1 0 2
  · exact H.1 1 0
  · exact H.1 1 1
  · exact H.1 1 2
  · exact H.1 2 0
  · exact H.1 2 1
  · exact H.1 2 2
  · exact H.2.1 0
  · exact H.2.1 1
  · exact H.2.1 2
  · exact H.2.2.1 0
  · exact H.2.2.1 1
  · exact H.2.2.1 2
  · exact H.2.2.2


end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

structure ChartParameters where
  k : ℚ
  A : ℚ
  d : ℚ
  firstTail : ℚ
  secondTail : ℚ

structure ChartFacts (θ : ChartParameters) (p : ℝ) (X : Matrix3)
    (o : Fin 3 → Fin 3 → Fin 3) (s : Fin 3 → Fin 3 → Bool) : Prop where
  pOne : 1≤p
  ALimit : θ.A≤3
  chart : OrderedChart p θ.k θ.A θ.d X o s
  fullCap : ∀ i,lpNorm p (pair X i)≤signedPair X s i (o i 0)+
    (θ.firstTail:ℝ)*signedPair X s i (o i 1)+(θ.secondTail:ℝ)*signedPair X s i (o i 2)

inductive BaseRule where
  | totalCap | totalOne
  | bound (j : Fin 16) (upper : Bool)
  | rowTotal (i : Fin 3) | pairPlusRow (i : Fin 3) | pairTotal (i : Fin 3) | totalPair (i : Fin 3)
  | reverseTriangle (i : Fin 3) (swap : Bool)
  | pairNonneg (i : Fin 3) | rowNonneg (i : Fin 3)
  | entryBound (i j : Fin 3) (upper : Bool)
  | columnBound (j : Fin 3) (upper : Bool)
  | smallestNonneg (i : Fin 3) | smallestMiddle (i : Fin 3) | middleLargest (i : Fin 3)
  | largestLeNorm (i : Fin 3) | largestGeFraction (i : Fin 3) | fullCap (i : Fin 3)
  | sumRow (positive : Bool)

def cyclicOther (i : Fin 3) (swap : Bool) : Fin 3 :=
  if swap then ![2,2,1] i else ![1,0,0] i

private theorem cyclicOther_distinct (i : Fin 3) (b : Bool) :
    i≠cyclicOther i b ∧ i≠cyclicOther i (!b) ∧ cyclicOther i b≠cyclicOther i (!b) := by
  revert i b
  decide

def signedForm (b : Bool) (f : FrameForm) : FrameForm := if b then f else -f

def sumRowForm : FrameForm := rowForm 0+rowForm 1+rowForm 2

def BaseRule.row (θ : ChartParameters) (o : Fin 3 → Fin 3 → Fin 3) (s : Fin 3 → Fin 3 → Bool) :
    BaseRule → Row 16
  | .totalCap => asRow totalNormForm θ.A
  | .totalOne => asRow (-totalNormForm) (-1)
  | .bound j b => asRow (signedForm b (unitForm j)) 3
  | .rowTotal i => asRow (rowForm i-totalNormForm)
  | .pairPlusRow i => asRow (pairNormForm i+rowForm i) 3
  | .pairTotal i => asRow (pairNormForm i-totalNormForm-rowForm i)
  | .totalPair i => asRow (totalNormForm-rowForm i-pairNormForm i)
  | .reverseTriangle i b => asRow (rowForm (cyclicOther i b)-rowForm (cyclicOther i (!b))-pairNormForm i)
  | .pairNonneg i => asRow (-pairNormForm i)
  | .rowNonneg i => asRow (-rowForm i)
  | .entryBound i j b => asRow (signedForm b (coordForm i j)-rowForm i)
  | .columnBound j b => asRow (signedForm b (totalForm j)-totalNormForm)
  | .smallestNonneg i => asRow (-(signedPairForm s i (o i 2)))
  | .smallestMiddle i => asRow (signedPairForm s i (o i 2)-signedPairForm s i (o i 1))
  | .middleLargest i => asRow (signedPairForm s i (o i 1)-signedPairForm s i (o i 0))
  | .largestLeNorm i => asRow (signedPairForm s i (o i 0)-pairNormForm i)
  | .largestGeFraction i => asRow ((fun j => θ.d*pairNormForm i j)-signedPairForm s i (o i 0))
  | .fullCap i => asRow (pairNormForm i-signedPairForm s i (o i 0)-
      (fun j => θ.firstTail*signedPairForm s i (o i 1) j)-
      (fun j => θ.secondTail*signedPairForm s i (o i 2) j))
  | .sumRow b => asRow (signedForm b sumRowForm) (if b then 3 else -3)

theorem BaseRule.sound {θ : ChartParameters} {p : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (h : ChartFacts θ p X o s) (r : BaseRule) : (r.row θ o s).eval (chartPoint p X)≤(r.row θ o s).bound := by
  have f := raw_linear_data h.pOne X h.chart.raw
  have hA : (θ.A:ℝ)≤3 := by exact_mod_cast h.ALimit
  have hAbs := chartPoint_bounded h.pOne h.chart.raw hA
  cases r <;> simp only [BaseRule.row,asRow_eval,asRow_bound,dot_unit,dot_add,dot_sub,dot_neg,
    dot_mul_const,dot_row,dot_pairNorm,dot_totalNorm,dot_coord,dot_total,dot_signedPair,
    Rat.cast_ofNat,Rat.cast_one,Rat.cast_neg,Rat.cast_zero]
  · exact f.Tcap
  · linarith only [f.Tone]
  · rename_i j b
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,dot_unit]
    · exact (neg_le_abs _).trans (hAbs j)
    · exact (le_abs_self _).trans (hAbs j)
  · rename_i i; linarith only [f.Ntotal i]
  · rename_i i; linarith only [f.Ptriangle i]
  · rename_i i; linarith only [f.Ptotal i]
  · rename_i i; linarith only [f.Tpair i]
  · rename_i i b
    obtain ⟨h₁,h₂,h₃⟩ := cyclicOther_distinct i b
    linarith only [f.reverse _ _ _ h₁ h₂ h₃]
  · rename_i i; linarith only [f.Pnonneg i]
  · rename_i i; linarith only [f.Nnonneg i]
  · rename_i i j b
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,dot_coord]
    · linarith only [(f.coord i j).1]
    · linarith only [(f.coord i j).2]
  · rename_i j b
    have H : -lpNorm p (total X)≤total X j ∧ total X j≤lpNorm p (total X) := by
      simpa only [total_eq,Pi.add_apply] using f.column j
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,dot_total]
    · linarith only [H.1]
    · linarith only [H.2]
  · rename_i i; linarith only [(h.chart.ordered i).1]
  · rename_i i; linarith only [(h.chart.ordered i).2.1]
  · rename_i i; linarith only [(h.chart.ordered i).2.2]
  · rename_i i
    have N : |signedPair X s i (o i 0)|≤lpNorm p (pair X i) := by
      rw [abs_signedPair]
      simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm h.pOne (pair X i) (o i 0)
    exact sub_nonpos.mpr ((le_abs_self _).trans N)
  · rename_i i; exact sub_nonpos.mpr (h.chart.main i)
  · rename_i i; linarith only [h.fullCap i]
  · rename_i b
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,sumRowForm,
      dot_add,dot_row,Rat.cast_ofNat,Rat.cast_neg]
    · linarith only [f.sum]
    · linarith only [f.sum]

def objectiveRow (k L : ℚ) : Row 16 := asRow
  ((fun j => k*(pairNormForm 0+pairNormForm 1+pairNormForm 2) j)-totalNormForm) L

theorem objectiveRow_absurd {θ : ChartParameters} {p : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool} (h : ChartFacts θ p X o s)
    (L : ℚ) (hl : L<6*θ.k-3)
    (goal : (objectiveRow θ.k L).eval (chartPoint p X)≤(objectiveRow θ.k L).bound) : False := by
  have hL : (L:ℝ)<6*(θ.k:ℝ)-3 := by exact_mod_cast hl
  have f := (raw_linear_data h.pOne X h.chart.raw).failure
  simp only [objectiveRow,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_add,dot_pairNorm,dot_totalNorm] at goal
  linarith only [goal,f,hL]


end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

structure RatioBounds where
  loM : ℚ
  hiM : ℚ
  loS : ℚ
  hiS : ℚ

abbrev RatioRanges := Fin 3 → RatioBounds

def RatioRanges.Contains (R : RatioRanges) (X : Matrix3)
    (o : Fin 3 → Fin 3 → Fin 3) (s : Fin 3 → Fin 3 → Bool) : Prop :=
  ∀ i, ((R i).loM:ℝ)*signedPair X s i (o i 0)≤signedPair X s i (o i 1) ∧
    signedPair X s i (o i 1)≤((R i).hiM:ℝ)*signedPair X s i (o i 0) ∧
      ((R i).loS:ℝ)*signedPair X s i (o i 0)≤signedPair X s i (o i 2) ∧
        signedPair X s i (o i 2)≤((R i).hiS:ℝ)*signedPair X s i (o i 0)

def tailRatioRanges (hi : ℚ) : RatioRanges := fun _ => ⟨0,hi,0,hi⟩

theorem RatioRanges.start_contains {θ : ChartParameters} {p : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool} (h : ChartFacts θ p X o s) :
    (tailRatioRanges 1).Contains X o s := by
  intro i
  have H := h.chart.ordered i
  simpa only [tailRatioRanges,Rat.cast_one,Rat.cast_zero,zero_mul,one_mul] using
    And.intro (H.1.trans H.2.1) (And.intro H.2.2 (And.intro H.1 (H.2.1.trans H.2.2)))

def RatioBounds.cut (r : RatioBounds) (small upper : Bool) : RatioBounds :=
  if small then
    let mid := (r.loS+r.hiS)/2
    if upper then {r with loS := mid} else {r with hiS := mid}
  else
    let mid := (r.loM+r.hiM)/2
    if upper then {r with loM := mid} else {r with hiM := mid}

def RatioRanges.bisect (R : RatioRanges) (i : Fin 3) (small upper : Bool) : RatioRanges :=
  Function.update R i ((R i).cut small upper)

theorem RatioRanges.covers_bisection (R : RatioRanges) {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (h : R.Contains X o s) (i : Fin 3) (small : Bool) :
    (R.bisect i small false).Contains X o s ∨ (R.bisect i small true).Contains X o s := by
  rcases h i with ⟨h₀,h₁,h₂,h₃⟩
  cases small
  · by_cases H : signedPair X s i (o i 1)≤↑(((R i).loM+(R i).hiM)/2)*signedPair X s i (o i 0)
    · left; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using And.intro h₀ (And.intro H (And.intro h₂ h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
    · right; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using
          And.intro (lt_of_not_ge H).le (And.intro h₁ (And.intro h₂ h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
  · by_cases H : signedPair X s i (o i 2)≤↑(((R i).loS+(R i).hiS)/2)*signedPair X s i (o i 0)
    · left; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using And.intro h₀ (And.intro h₁ (And.intro h₂ H))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
    · right; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using
          And.intro h₀ (And.intro h₁ (And.intro (lt_of_not_ge H).le h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k

structure AffineCap where
  constant : ℚ
  middle : ℚ
  small : ℚ

def ratioRow (o : Fin 3 → Fin 3 → Fin 3) (s : Fin 3 → Fin 3 → Bool) (R : RatioRanges) (i : Fin 3)
    (small upper : Bool) : Row 16 :=
  let U := signedPairForm s i (o i (if small then 2 else 1))
  let M := signedPairForm s i (o i 0)
  let c := if small then (if upper then (R i).hiS else (R i).loS)
    else if upper then (R i).hiM else (R i).loM
  asRow (if upper then U-(fun j => c*M j) else (fun j => c*M j)-U)

theorem ratioRow_sound {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool} {R : RatioRanges}
    {X : Matrix3} (hj : R.Contains X o s) (p : ℝ) (i : Fin 3) (small upper : Bool) :
    (ratioRow o s R i small upper).eval (chartPoint p X)≤(ratioRow o s R i small upper).bound := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hj i
  cases small <;> cases upper <;> simp only [ratioRow,Bool.false_eq_true,if_false,if_true,asRow_eval,
    asRow_bound,dot_sub,dot_mul_const,dot_signedPair,Rat.cast_zero] <;> linarith only [h₀,h₁,h₂,h₃]

def capRow (cap : AffineCap) (o : Fin 3 → Fin 3 → Fin 3) (s : Fin 3 → Fin 3 → Bool) (i : Fin 3) : Row 16 :=
  asRow (pairNormForm i-(fun j => cap.constant*signedPairForm s i (o i 0) j)-
    (fun j => cap.middle*signedPairForm s i (o i 1) j)-(fun j => cap.small*signedPairForm s i (o i 2) j))

theorem capRow_sound (cap : AffineCap) {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    {X : Matrix3} {p : ℝ} (i : Fin 3) (bound : lpNorm p (pair X i) ≤
      (cap.constant:ℝ)*signedPair X s i (o i 0)+(cap.middle:ℝ)*signedPair X s i (o i 1)+
        (cap.small:ℝ)*signedPair X s i (o i 2)) :
    (capRow cap o s i).eval (chartPoint p X)≤(capRow cap o s i).bound := by
  simp only [capRow,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_pairNorm,dot_signedPair,Rat.cast_zero]
  linarith only [bound]

def lpSupportRow {n : ℕ} (a : SupportCertificate n) (kind : Fin 4) : Row 16 :=
  let i := Fin.ofNat 3 kind.val
  let F (j : Fin 3) := if kind.val=3 then totalForm j else coordForm i j
  let M := if kind.val=3 then totalNormForm else rowForm i
  asRow ((fun k => a.weights 0*F 0 k)+(fun k => a.weights 1*F 1 k)+(fun k => a.weights 2*F 2 k)-M)

theorem lpSupportRow_sound {n : ℕ} {grid : PowerGrid n} {b q : ℚ} (hn : 0<n) (hb : 1<b) (hq : 1<q)
    (hq₂ : q≤2) (hRatio : b/(b-1)=q) (hg : grid.Valid q q)
    (a : SupportCertificate n) (ha : a.Valid grid q) {p : ℝ} (hp : 1<p) (hpb : p≤b) (X : Matrix3)
    (kind : Fin 4) : (lpSupportRow a kind).eval (chartPoint p X)≤(lpSupportRow a kind).bound := by
  simp only [lpSupportRow,asRow_eval,asRow_bound]
  by_cases h : kind.val=3
  · have H := SupportCertificate.sound hn hb hq hq₂ hRatio hg a ha hp hpb (total X)
    simp only [h,if_true,dot_add,dot_sub,dot_mul_const,dot_total,dot_totalNorm,Rat.cast_zero]
    rw [Fin.sum_univ_three] at H
    linarith only [H]
  · let i := Fin.ofNat 3 kind.val
    have H := SupportCertificate.sound hn hb hq hq₂ hRatio hg a ha hp hpb (X i)
    simp only [h,if_false,dot_add,dot_sub,dot_mul_const,dot_coord,dot_row,Rat.cast_zero]
    rw [Fin.sum_univ_three] at H
    dsimp only [i] at H
    linarith only [H]


end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000


abbrev PositiveOrdered (p k A d : ℝ) (Y : Matrix3)
    (o : Fin 3 → Fin 3 → Fin 3) : Prop :=
  OrderedChart p k A d Y o (fun _ _ => true) ∧ ∀ i,o i 0=i

abbrev SmallPairTails (rho : ℝ) (Y : Matrix3) : Prop :=
  ∀ i j : Fin 3, i≠j → pair Y i j≤rho*pair Y i i

theorem positiveTailRanges {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hX : PositiveOrdered p k A d X o) {rho : ℚ} (h : SmallPairTails (rho:ℝ) X) :
    (tailRatioRanges rho).Contains X o (fun _ _ => true) := by
  intro i
  have hne (j : Fin 3) (hj : j≠0) : i≠o i j := by
    exact fun he => hj (((hX.1.permutation i).1 ((hX.2 i).trans he)).symm)
  have h₁ := h i (o i 1) (hne 1 (by decide))
  have h₂ := h i (o i 2) (hne 2 (by decide))
  have O := hX.1.ordered i
  simp only [tailRatioRanges,Rat.cast_zero,zero_mul,signedPair,signValue,if_true,one_mul,hX.2] at O ⊢
  exact ⟨O.1.trans O.2.1,h₁,O.1,h₂⟩

structure RectangleCap where
  domain : RatioBounds
  affine : AffineCap

def RectangleCap.Corner (C : RectangleCap) (a : ℝ) (x y : ℚ) : Prop :=
  lpNorm a ![1,(x:ℝ),(y:ℝ)]≤(C.affine.constant:ℝ)+(C.affine.middle:ℝ)*(x:ℝ)+(C.affine.small:ℝ)*(y:ℝ)

def RectangleCap.Valid (C : RectangleCap) (a : ℝ) : Prop :=
  C.domain.loM<C.domain.hiM ∧ C.domain.loS<C.domain.hiS ∧
    C.Corner a C.domain.loM C.domain.loS ∧ C.Corner a C.domain.loM C.domain.hiS ∧
      C.Corner a C.domain.hiM C.domain.loS ∧ C.Corner a C.domain.hiM C.domain.hiS

theorem RectangleCap.sound {C : RectangleCap} {p a : ℝ} (ha : 1≤a) (hpa : a≤p) (hC : C.Valid a)
    {θ : ChartParameters} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (hX : ChartFacts θ p X o s) {R : RatioRanges} (hr : R.Contains X o s) (i : Fin 3)
    (he : R i=C.domain) (hm : 0<signedPair X s i (o i 0)) :
    (capRow C.affine o s i).eval (chartPoint p X)≤(capRow C.affine o s i).bound := by
  have B := hr i
  rw [he] at B
  apply capRow_sound C.affine i
  exact chart_rectangle_cap (c:=(C.affine.constant:ℝ)) (b:=(C.affine.middle:ℝ)) (b':=(C.affine.small:ℝ))
    ha hpa (by exact_mod_cast hC.1) (by exact_mod_cast hC.2.1)
    hC.2.2.1 hC.2.2.2.1 hC.2.2.2.2.1 hC.2.2.2.2.2 X o s hX.chart i hm B.1 B.2.1 B.2.2.1 B.2.2.2

structure NamedSupport (n : ℕ) where
  kind : Fin 4
  witness : SupportCertificate n

def decodeChartSupport {n : ℕ} (grid : PowerGrid n) (hn : 0<n) (q : ℚ) (word index : ℕ) : NamedSupport n :=
  let code := word >>> (86*index)
  let weights (i : Fin 3) : ℤ := (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000
  ⟨Fin.ofNat 4 code,packedSupportCertificate grid hn q weights⟩

inductive ChartRule (numSupports numCaps : ℕ) where
  | base (r : BaseRule)
  | ratio (i : Fin 3) (small upper : Bool)
  | cap (i : Fin 3) (index : Fin numCaps)
  | support (index : Fin numSupports)
  | extra

structure ChartReplay (n ns nc : ℕ) where
  parameters : ChartParameters
  orders : Fin 3 → Fin 3 → Fin 3
  signs : Fin 3 → Fin 3 → Bool
  support : Fin ns → NamedSupport n
  caps : Fin nc → RectangleCap
  extra : Row 16

def ChartRule.row {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) : ChartRule ns nc → Row 16
  | .base r => r.row M.parameters M.orders M.signs
  | .ratio i s b => ratioRow M.orders M.signs R i s b
  | .cap i k => capRow (M.caps k).affine M.orders M.signs i
  | .support k => lpSupportRow (M.support k).witness (M.support k).kind
  | .extra => M.extra

def ChartRule.Valid {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) : ChartRule ns nc → Prop
  | .cap i k =>
    let a := R i
    let b := (M.caps k).domain
    a.loM=b.loM ∧ a.hiM=b.hiM ∧ a.loS=b.loS ∧ a.hiS=b.hiS
  | _ => True

private theorem eq_ratioBounds {a b : RatioBounds}
    (h : a.loM=b.loM ∧ a.hiM=b.hiM ∧ a.loS=b.loS ∧ a.hiS=b.hiS) : a=b := by
  cases a
  cases b
  simp only [RatioBounds.mk.injEq]
  exact h

instance {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) (q : ChartRule ns nc) :
    Decidable (q.Valid M R) := by
  cases q <;> unfold ChartRule.Valid <;> infer_instance

structure ChartReplayFacts {n ns nc : ℕ} (M : ChartReplay n ns nc)
    (p a : ℝ) (b q : ℚ) (grid : PowerGrid n) (X : Matrix3) : Prop where
  chart : ChartFacts M.parameters p X M.orders M.signs
  pGt : 1<p
  exponentLower : 1≤a
  exponentUpper : (1:ℚ)<b
  aLeP : a≤p
  pLeB : p≤b
  qGt : 1<q
  qLeTwo : q≤2
  conjugate : b/(b-1)=q
  gridSize : 0<n
  gridValid : grid.Valid q q
  supportValid : ∀ j, (M.support j).witness.Valid grid q
  capValid : ∀ j,(M.caps j).Valid a
  mainPos : ∀ i,0<signedPair X M.signs i (M.orders i 0)
  extraHolds : M.extra.eval (chartPoint p X)≤M.extra.bound

theorem ChartRule.sound {n ns nc : ℕ} {M : ChartReplay n ns nc}
    {p a : ℝ} {b q : ℚ} {grid : PowerGrid n} {X : Matrix3} (h : ChartReplayFacts M p a b q grid X)
    {R : RatioRanges} (hR : R.Contains X M.orders M.signs) (r : ChartRule ns nc) (hv : r.Valid M R) :
    (r.row M R).eval (chartPoint p X)≤(r.row M R).bound := by
  cases r with
  | base t => exact t.sound h.chart
  | ratio i s b => exact ratioRow_sound hR p i s b
  | cap i j =>
      exact RectangleCap.sound h.exponentLower h.aLeP (h.capValid j) h.chart hR i
        (eq_ratioBounds hv) (h.mainPos i)
  | support j =>
      exact lpSupportRow_sound h.gridSize h.exponentUpper h.qGt h.qLeTwo h.conjugate
        h.gridValid (M.support j).witness (h.supportValid j) h.pGt h.pLeB X (M.support j).kind
  | extra => exact h.extraHolds

structure ReplayLeaf (ns nc : ℕ) where
  count : ℕ
  rules : Fin count → ChartRule ns nc
  multipliers : Fin count → ℚ
  lower : ℚ
  objective : Bool

def decodeBaseRule (code : ℕ) : BaseRule :=
  if code=0 then .totalCap
  else if code=1 then .totalOne
  else if code<34 then .bound (Fin.ofNat 16 ((code-2)/2)) (decide (code%2=0))
  else
    let i := Fin.ofNat 3 ((code-34)/26)
    let slot := (code-34)%26
    if slot<8 then
      (![.rowTotal i,.pairPlusRow i,.pairTotal i,.totalPair i,.reverseTriangle i false,
        .reverseTriangle i true,.pairNonneg i,.rowNonneg i] : Fin 8 → BaseRule) (Fin.ofNat 8 slot)
    else if slot<20 then
      let j := Fin.ofNat 3 ((slot-8)/4)
      let c := (slot-8)%4
      if c<2 then .entryBound i j (decide (c=0)) else .columnBound j (decide (c=2))
    else
      (![.smallestNonneg i,.smallestMiddle i,.middleLargest i,.largestLeNorm i,
        .largestGeFraction i,.fullCap i] : Fin 6 → BaseRule) (Fin.ofNat 6 (slot-20))

def decodeChartRule {ns nc : ℕ} (code : ℕ) : ChartRule ns nc :=
  if code<112 then .base (decodeBaseRule code)
  else if code<114 then .base (.sumRow (decide (code=113)))
  else if code<128 then .extra
  else if code<140 then
    let c := code-128
    .ratio (Fin.ofNat 3 (c/4)) (decide (2≤c%4)) (decide (c%2=1))
  else if code<1024 then
    let idx := (code-256)%256
    if h : idx<nc then .cap (Fin.ofNat 3 ((code-256)/256)) ⟨idx,h⟩ else .extra
  else if h : code-1024<ns then .support ⟨code-1024,h⟩ else .extra

def decodeReplayLeaf {ns nc : ℕ} (count word : ℕ) (bound : ℚ) (objective : Bool) : ReplayLeaf ns nc :=
  let code (i : Fin count) := (word >>> (52*i.val)) % (2^52)
  ⟨count,fun i => decodeChartRule (code i%4096),fun i => ((code i/4096:ℕ):ℚ)/100000000,bound,objective⟩

def ReplayLeaf.goal {n ns nc : ℕ} (M : ChartReplay n ns nc) (c : ReplayLeaf ns nc) : Row 16 :=
  if c.objective then objectiveRow M.parameters.k (-c.lower) else asRow 0 (-c.lower)

def ReplayLeaf.Valid {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) (c : ReplayLeaf ns nc) : Prop :=
  (if c.objective then 3-6*M.parameters.k<c.lower else 0<c.lower) ∧
  (∀ j, (c.rules j).Valid M R ∧ 0≤c.multipliers j) ∧
  certificateBound (fun j => (c.rules j).row M R) c.multipliers 3 (c.goal M)≤(c.goal M).bound

instance {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) (c : ReplayLeaf ns nc) :
    Decidable (c.Valid M R) := by
  unfold ReplayLeaf.Valid
  infer_instance

theorem ReplayLeaf.sound {n ns nc : ℕ} {M : ChartReplay n ns nc}
    {p a : ℝ} {b q : ℚ} {grid : PowerGrid n} {X : Matrix3} (h : ChartReplayFacts M p a b q grid X)
    {R : RatioRanges} (hR : R.Contains X M.orders M.signs) (c : ReplayLeaf ns nc) (hc : c.Valid M R) : False := by
  have hA : (M.parameters.A:ℝ)≤3 := by exact_mod_cast h.chart.ALimit
  have H := HlawkaSchatten.LinearCertificate.sound (fun j => (c.rules j).row M R) c.multipliers 3 (c.goal M)
    (chartPoint p X) (fun j => (hc.2.1 j).2) (fun j => (c.rules j).sound h hR (hc.2.1 j).1)
    (by norm_num; exact chartPoint_bounded h.chart.pOne h.chart.chart.raw hA) hc.2.2
  by_cases ho : c.objective = true
  · have hb : 3-6*M.parameters.k<c.lower := by simpa only [ho,if_true] using hc.1
    exact objectiveRow_absurd h.chart (-c.lower) (by linarith only [hb]) (by simpa only [ReplayLeaf.goal,ho,if_true] using H)
  · have hb : 0<c.lower := by simpa only [ho,Bool.false_eq_true,if_false] using hc.1
    have hB : (0:ℝ)<c.lower := by exact_mod_cast hb
    simp only [ReplayLeaf.goal,ho,Bool.false_eq_true,if_false,asRow_eval,dot_zero,asRow_bound,Rat.cast_neg] at H
    linarith only [H,hB]

inductive ChartTree (ns nc : ℕ) where
  | split (i : Fin 3) (small : Bool) (left right : ChartTree ns nc)
  | order (i : Fin 3)
  | leaf (l : ReplayLeaf ns nc)

def ChartTree.Valid {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) : ChartTree ns nc → Prop
  | .split i s u v => u.Valid M (R.bisect i s false) ∧ v.Valid M (R.bisect i s true)
  | .order i => (R i).hiM<(R i).loS
  | .leaf l => l.Valid M R

def ChartTree.decideValid {n ns nc : ℕ} (M : ChartReplay n ns nc) (t : ChartTree ns nc)
    (R : RatioRanges) : Decidable (t.Valid M R) :=
  match t with
  | .split i s u v =>
    let _ := u.decideValid M (R.bisect i s false)
    let _ := v.decideValid M (R.bisect i s true)
    inferInstanceAs <| Decidable (u.Valid M (R.bisect i s false) ∧ v.Valid M (R.bisect i s true))
  | .order i => inferInstanceAs <| Decidable ((R i).hiM<(R i).loS)
  | .leaf l => inferInstanceAs <| Decidable (l.Valid M R)

instance {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) (t : ChartTree ns nc) :
    Decidable (t.Valid M R) := t.decideValid M R

theorem ChartTree.sound {n ns nc : ℕ} {M : ChartReplay n ns nc}
    {p a : ℝ} {b q : ℚ} {grid : PowerGrid n} {X : Matrix3} (h : ChartReplayFacts M p a b q grid X)
    {R : RatioRanges} (hR : R.Contains X M.orders M.signs) (t : ChartTree ns nc) (ht : t.Valid M R) : False := by
  induction t generalizing R with
  | split i s u v left right =>
    rcases R.covers_bisection hR i s with a | b
    · exact left a ht.1
    · exact right b ht.2
  | order i =>
    have hr : ((R i).hiM:ℝ)<(R i).loS := by exact_mod_cast ht
    have hin := hR i
    have H := (hin.2.2.1.trans (h.chart.chart.ordered i).2.1).trans hin.2.1
    exact (not_lt_of_ge H) (mul_lt_mul_of_pos_right hr (h.mainPos i))
  | leaf l => exact l.sound h hR ht

private def listBound {m : ℕ} (rows : Fin m → Row 16) (weights : Fin m → ℚ) (goal : Row 16) : ℚ :=
  (List.ofFn fun i => weights i*(rows i).bound).sum +
    3*(List.ofFn fun j => |goal.coefficient j-(List.ofFn fun i => weights i*(rows i).coefficient j).sum|).sum

private theorem listBound_eq {m : ℕ} (rows : Fin m → Row 16) (weights : Fin m → ℚ) (goal : Row 16) :
    listBound rows weights goal=certificateBound rows weights 3 goal := by
  simp only [listBound,certificateBound,combined,List.sum_ofFn]

def ReplayLeaf.check {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) (l : ReplayLeaf ns nc) : Bool :=
  (if l.objective then decide (3-6*M.parameters.k<l.lower) else decide (0<l.lower)) &&
  (List.finRange l.count).all (fun j => decide ((l.rules j).Valid M R) && decide (0≤l.multipliers j)) &&
  decide (listBound (fun j => (l.rules j).row M R) l.multipliers (l.goal M)≤(l.goal M).bound)

theorem ReplayLeaf.valid_of_check {n ns nc : ℕ} {M : ChartReplay n ns nc} {R : RatioRanges}
    (l : ReplayLeaf ns nc) (h : l.check M R=true) : l.Valid M R := by
  simp only [ReplayLeaf.check,Bool.and_eq_true] at h
  refine ⟨?_,?_,?_⟩
  · by_cases ho : l.objective=true
    · simp only [ho,if_true] at h ⊢
      exact of_decide_eq_true h.1.1
    · simp only [ho,Bool.false_eq_true,if_false] at h ⊢
      exact of_decide_eq_true h.1.1
  · intro j
    have hj := List.all_eq_true.mp h.1.2 j (by simp)
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hj).1,of_decide_eq_true (Bool.and_eq_true_iff.mp hj).2⟩
  · rw [← listBound_eq]
    exact of_decide_eq_true h.2

def ChartTree.check {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) : ChartTree ns nc → Bool
  | .split i s u v => u.check M (R.bisect i s false) && v.check M (R.bisect i s true)
  | .order i => decide ((R i).hiM<(R i).loS)
  | .leaf l => l.check M R

theorem ChartTree.valid_of_check {n ns nc : ℕ} {M : ChartReplay n ns nc}
    {R : RatioRanges} (t : ChartTree ns nc) (ht : t.check M R=true) : t.Valid M R := by
  induction t generalizing R with
  | split i s u v left right =>
    exact ⟨left (Bool.and_eq_true_iff.mp ht).1,right (Bool.and_eq_true_iff.mp ht).2⟩
  | order i => exact of_decide_eq_true ht
  | leaf l => exact l.valid_of_check ht


end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def upperPowerCheck (x a y : ℚ) : Prop :=
  if x=0 then 0≤y else
    let X := logWitnessFor x
    let Y := logWitnessFor y
    X.Valid x ∧ Y.Valid y ∧ a*(X.bounds.2:ℚ)≤(Y.bounds.1:ℚ)

private instance (x a y : ℚ) : Decidable (upperPowerCheck x a y) := by
  unfold upperPowerCheck
  split <;> infer_instance

private theorem upperPowerCheck_sound {x a y : ℚ} (H : upperPowerCheck x a y) (ha : 0<a) :
    (x:ℝ)^(a:ℝ)≤(y:ℝ) := by
  by_cases hx : x=0
  · subst x
    have hA : (0:ℝ)<a := by exact_mod_cast ha
    have h : 0≤y := by simpa only [upperPowerCheck,if_true] using H
    rw [Rat.cast_zero,Real.zero_rpow hA.ne']
    exact_mod_cast h
  · unfold upperPowerCheck at H
    rw [if_neg hx] at H
    exact rational_rpow_upper (logWitnessFor x) (logWitnessFor y) H.1 H.2.1 ha.le H.2.2

private def lowerPowerCheck (x a y : ℚ) : Prop :=
  let X := logWitnessFor x
  let Y := logWitnessFor y
  X.Valid x ∧ Y.Valid y ∧ (Y.bounds.2:ℚ)≤a*(X.bounds.1:ℚ)

private instance (x a y : ℚ) : Decidable (lowerPowerCheck x a y) := by
  unfold lowerPowerCheck
  infer_instance

private theorem lowerPowerCheck_sound {x a y : ℚ} (H : lowerPowerCheck x a y) (ha : 0<a) :
    (y:ℝ)≤(x:ℝ)^(a:ℝ) :=
  rational_rpow_lower (logWitnessFor x) (logWitnessFor y) H.1 H.2.1 ha.le H.2.2

structure VertexPowerData where
  upperX : ℚ
  upperY : ℚ

def VertexPowerData.Valid (c : VertexPowerData) (p x y r : ℚ) : Prop :=
  0 < p ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 < r ∧ upperPowerCheck x p c.upperX ∧
    upperPowerCheck y p c.upperY ∧ lowerPowerCheck r p (1+c.upperX+c.upperY)

instance (c : VertexPowerData) (p x y r : ℚ) : Decidable (c.Valid p x y r) := by
  unfold VertexPowerData.Valid
  infer_instance

theorem VertexPowerData.sound {c : VertexPowerData} {p x y r : ℚ} (H : c.Valid p x y r) :
    lpNorm (p:ℝ) ![1,(x:ℝ),(y:ℝ)]≤(r:ℝ) := by
  have hp : (0:ℝ)<p := by exact_mod_cast H.1
  have hx : (0:ℝ)≤x := by exact_mod_cast H.2.1
  have hy : (0:ℝ)≤y := by exact_mod_cast H.2.2.1
  have hr : (0:ℝ)<r := by exact_mod_cast H.2.2.2.1
  have hX := upperPowerCheck_sound H.2.2.2.2.1 H.1
  have hY := upperPowerCheck_sound H.2.2.2.2.2.1 H.1
  have hR := lowerPowerCheck_sound H.2.2.2.2.2.2 H.1
  have hS : (1:ℝ)+(x:ℝ)^(p:ℝ)+(y:ℝ)^(p:ℝ)≤(r:ℝ)^(p:ℝ) := by
    push_cast at hR
    linarith only [hX,hY,hR]
  have hB := Real.rpow_le_rpow (by positivity : 0≤(1:ℝ)+(x:ℝ)^(p:ℝ)+(y:ℝ)^(p:ℝ))
    hS (one_div_nonneg.mpr hp.le)
  rw [one_div,Real.rpow_rpow_inv hr.le hp.ne'] at hB
  unfold lpNorm
  simp only [Fin.sum_univ_three,Real.norm_eq_abs]
  change (|(1:ℝ)|^(p:ℝ)+|(x:ℝ)|^(p:ℝ)+|(y:ℝ)|^(p:ℝ))^(1/(p:ℝ)) ≤ (r:ℝ)
  rw [abs_one,Real.one_rpow,abs_of_nonneg hx,abs_of_nonneg hy,one_div]
  exact hB

def RectangleCap.value (C : RectangleCap) (x y : ℚ) : ℚ :=
  C.affine.constant+C.affine.middle*x+C.affine.small*y

def RectanglePowerData.Valid (caps : Fin 4 → VertexPowerData) (C : RectangleCap) (p : ℚ) : Prop :=
  let l := C.domain.loM
  let u := C.domain.hiM
  let v := C.domain.loS
  let w := C.domain.hiS
  l<u ∧ v<w ∧ (caps 0).Valid p l v (C.value l v) ∧ (caps 1).Valid p l w (C.value l w) ∧
    (caps 2).Valid p u v (C.value u v) ∧ (caps 3).Valid p u w (C.value u w)

instance (caps : Fin 4 → VertexPowerData) (C : RectangleCap) (p : ℚ) :
    Decidable (RectanglePowerData.Valid caps C p) := by
  unfold RectanglePowerData.Valid
  infer_instance

theorem RectanglePowerData.sound {caps : Fin 4 → VertexPowerData} {C : RectangleCap} {p : ℚ}
    (h : RectanglePowerData.Valid caps C p) : C.Valid (p:ℝ) := by
  have corner {v : VertexPowerData} {x y : ℚ} (H : v.Valid p x y (C.value x y)) :
      C.Corner (p:ℝ) x y := by
    unfold RectangleCap.Corner
    have hv := VertexPowerData.sound H
    unfold RectangleCap.value at hv
    push_cast at hv
    exact hv
  exact ⟨h.1,h.2.1,corner h.2.2.1,corner h.2.2.2.1,corner h.2.2.2.2.1,corner h.2.2.2.2.2⟩


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false

theorem pilot_ordered_majorant {p a ρ α β M u v : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hcorner1 : 1+ρ^a ≤ (1+α*ρ)^a)
    (hcorner2 : 1+2*ρ^a ≤ (1+(α+β)*ρ)^a)
    (hM : 0 ≤ M) (hvu : |v| ≤ |u|) (hu : |u| ≤ ρ*M) :
    (|M|^p+|u|^p+|v|^p)^(1/p) ≤ M+α*|u|+β*|v| := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let A := M-|u|/ρ
  let B := (|u|-|v|)/ρ
  let C := |v|/ρ
  have hA : 0 ≤ A := sub_nonneg.mpr ((div_le_iff₀ hρ).mpr (by simpa [mul_comm] using hu))
  have hB : 0 ≤ B := div_nonneg (sub_nonneg.mpr hvu) hρ.le
  have hC : 0 ≤ C := div_nonneg (abs_nonneg v) hρ.le
  let U : Fin 3 → ℝ := ![1,0,0]
  let V : Fin 3 → ℝ := ![1,ρ,0]
  let W : Fin 3 → ℝ := ![1,ρ,ρ]
  have hU : lpNorm p U = 1 := by
    simp [U,lpNorm,Fin.sum_univ_three,Real.norm_eq_abs,Real.zero_rpow hp0.ne']
  have bound (t z : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hz : 0 ≤ z)
      (h : 1+ρ^a+t^a ≤ (1+z)^a) : lpNorm p ![1,ρ,t] ≤ 1+z := by
    apply norm_cap_power_sum hp0 ha.le hap (by linarith) ![1,ρ,t]
    · intro i
      fin_cases i <;> simp [abs_of_nonneg hρ.le,abs_of_nonneg ht] <;> linarith
    · simpa [Fin.sum_univ_three,abs_of_nonneg hρ.le,abs_of_nonneg ht] using h
  have hV : lpNorm p V ≤ 1+α*ρ := by
    apply bound 0 (α*ρ) (by norm_num) (by norm_num) (mul_nonneg hα hρ.le)
    simpa [Real.zero_rpow ha.ne'] using hcorner1
  have hW : lpNorm p W ≤ 1+(α+β)*ρ := by
    apply bound ρ ((α+β)*ρ) hρ.le hρ1 (mul_nonneg (add_nonneg hα hβ) hρ.le)
    linarith only [hcorner2]
  have decompose : (![M,|u|,|v|] : Fin 3 → ℝ) = A • U + B • V + C • W := by
    funext i
    fin_cases i <;> simp [A,B,C,U,V,W,Pi.add_apply,smul_eq_mul] <;>
      field_simp [hρ.ne'] <;> ring
  have first : lpNorm p (A • U + B • V) ≤ A+B*(1+α*ρ) := by
    have h := lpNorm_add hp (A • U) (B • V)
    rw [lpNorm_smul hp0,lpNorm_smul hp0,abs_of_nonneg hA,abs_of_nonneg hB,hU,mul_one] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hV hB))
  have second : lpNorm p (A • U + B • V + C • W) ≤ A+B*(1+α*ρ)+C*(1+(α+β)*ρ) := by
    have h := lpNorm_add hp (A • U + B • V) (C • W)
    rw [lpNorm_smul hp0,abs_of_nonneg hC] at h
    exact h.trans (add_le_add first (mul_le_mul_of_nonneg_left hW hC))
  have e : lpNorm p (![M,|u|,|v|] : Fin 3 → ℝ) = (|M|^p+|u|^p+|v|^p)^(1/p) := by
    rw [HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p _ (i:=0) (j:=1) (k:=2)
      (by decide) (by decide) (by decide)]
    simp
  rw [← e,decompose]
  convert second using 1
  dsimp [A,B,C]
  field_simp [hρ.ne'] <;> ring

end HlawkaSchatten.DiagonalCutoff4


namespace HlawkaSchatten.DiagonalCutoff4

theorem pilot_chart_majorant {p k A d a rho alpha beta : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hcorner1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hcorner2 : 1+2*rho^a ≤ (1+(alpha+beta)*rho)^a)
    (X : Fin 3 → Fin 3 → ℝ) (orders : Fin 3 → Fin 3 → Fin 3)
    (signs : Fin 3 → Fin 3 → Bool) (hX : OrderedChart p k A d X orders signs)
    (i : Fin 3)
    (hratio : signedPair X signs i (orders i 1) ≤ rho*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0)+
      alpha*signedPair X signs i (orders i 1)+beta*signedPair X signs i (orders i 2) := by
  obtain ⟨h2,h21,h10⟩ := hX.ordered i
  have h1 : 0 ≤ signedPair X signs i (orders i 1) := h2.trans h21
  have h0 : 0 ≤ signedPair X signs i (orders i 0) := h1.trans h10
  have hh := pilot_ordered_majorant (M := signedPair X signs i (orders i 0))
    (u := signedPair X signs i (orders i 1)) (v := signedPair X signs i (orders i 2)) hp ha hap hrho hrho1 halpha hbeta hcorner1 hcorner2 h0
    (by simpa only [abs_of_nonneg h1,abs_of_nonneg h2] using h21)
    (by simpa only [abs_of_nonneg h1] using hratio)
  have he := HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p (pair X i)
    (i := orders i 0) (j := orders i 1) (k := orders i 2)
    ((hX.permutation i).1.ne (by decide)) ((hX.permutation i).1.ne (by decide))
    ((hX.permutation i).1.ne (by decide))
  rw [he]
  calc
    _ ≤ signedPair X signs i (orders i 0)+alpha*|signedPair X signs i (orders i 1)|+
        beta*|signedPair X signs i (orders i 2)| := by
      simpa only [abs_signedPair] using hh
    _ = _ := by rw [abs_of_nonneg h1,abs_of_nonneg h2]

end HlawkaSchatten.DiagonalCutoff4
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsRelative283d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10218494899070, 10218494899073), (10438318577586, 10438318577589), (10659458799283, 10659458799286),
  (10881903622084, 10881903622087), (11105641386794, 11105641386797), (11330660706382, 11330660706385), (11556950455818, 11556950455821),
  (11784499762431, 11784499762434), (12013297996748, 12013297996751), (12243334763788, 12243334763791), (12474599894778, 12474599894781),
  (12707083439279, 12707083439282), (12940775657671, 12940775657674), (13175667014004, 13175667014007), (13411748169174, 13411748169177),
  (13649009974414, 13649009974417), (13887443465076, 13887443465079), (14127039854694, 14127039854697), (14367790529306, 14367790529309),
  (14609687042026, 14609687042029), (14852721107846, 14852721107849), (15096884598664, 15096884598667), (15342169538516, 15342169538519),
  (15588568099009, 15588568099012), (15836072594939, 15836072594942), (16084675480093, 16084675480096), (16334369343211, 16334369343214),
  (16585146904115, 16585146904118), (16837001009988, 16837001009991), (17089924631794, 17089924631797), (17343910860845, 17343910860848),
  (17598952905488, 17598952905491), (17855044087921, 17855044087924), (18112177841133, 18112177841136), (18370347705944, 18370347705947),
  (18629547328169, 18629547328172), (18889770455869, 18889770455872), (19151010936715, 19151010936718), (19413262715430, 19413262715433),
  (19676519831335, 19676519831338), (19940776415971, 19940776415974), (20206026690808, 20206026690811), (20472264965026, 20472264965029),
  (20739485633379, 20739485633382), (21007683174125, 21007683174128), (21276852147024, 21276852147027), (21546987191405, 21546987191408),
  (21818083024297, 21818083024300), (22090134438613, 22090134438616), (22363136301400, 22363136301403), (22637083552142, 22637083552145),
  (22911971201114, 22911971201117), (23187794327787, 23187794327790), (23464548079290, 23464548079293), (23742227668906, 23742227668909),
  (24020828374628, 24020828374631), (24300345537747, 24300345537750), (24580774561485, 24580774561488), (24862110909675, 24862110909678),
  (25144350105472, 25144350105475), (25427487730103, 25427487730106), (25711519421657, 25711519421660), (25996440873905, 25996440873908),
  (26282247835158, 26282247835161)
]

def supportGridRelative283d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative283d80n64[i.val]!⟩

theorem supportGridValidRelative283d80n64 : supportGridRelative283d80n64.Valid (283/203:ℚ) (283/203:ℚ) := by
  decide +kernel


end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
set_option Elab.async false

namespace HlawkaSchatten.DiagonalCutoff4

private theorem middlePrimalMainLeNorm {p : ℝ} (hp : 1 ≤ p) (X : Matrix3)
    (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool) (i : Fin 3) :
    signedPair X signs i (orders i 0) ≤ lpNorm p (pair X i) := by
  calc
    _ ≤ |signedPair X signs i (orders i 0)| := le_abs_self _
    _ = |pair X i (orders i 0)| := abs_signedPair X signs i (orders i 0)
    _ ≤ lpNorm p (pair X i) := by
      simpa [Real.norm_eq_abs] using norm_apply_le_lpNorm hp (pair X i) (orders i 0)

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (141/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (434605372189/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1483917731529/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2434605372189/2000000000000 : ℝ) ^ (141/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2434605372189/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(141/40:ℚ)) ⟨2434605372189, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6828472296237/5000000000000 : ℝ) ^ (141/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6828472296237/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(141/40:ℚ)) ⟨6828472296237, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (141/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(42190583/32900000:ℚ),(17065047/8225000:ℚ),(730599/1000000:ℚ),(434605372189/2000000000000:ℚ),(1483917731529/10000000000000:ℚ)⟩
private def cap_relativeHlawka350Band0Box0530_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000157/2000000000000:ℚ),(148743/100000000:ℚ),(148743/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_0_valid : cap_relativeHlawka350Band0Box0530_0.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_0) (p:=(141/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(499118401463/500000000000:ℚ),(148673/100000000:ℚ),(1559301/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_1_valid : cap_relativeHlawka350Band0Box0530_1.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_1) (p:=(141/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(37731887849/5000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(37731887849/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(499118401463/500000000000:ℚ),(1559301/100000000:ℚ),(148673/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_2_valid : cap_relativeHlawka350Band0Box0530_2.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_2) (p:=(141/40:ℚ)) (caps:=![⟨(6555529799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000000157/2000000000000:ℚ),(148743/100000000:ℚ),(427011/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_3_valid : cap_relativeHlawka350Band0Box0530_3.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_3) (p:=(141/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(37731887849/5000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(37731887849/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996473605157/2000000000000:ℚ),(853623/100000000:ℚ),(1559301/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_4_valid : cap_relativeHlawka350Band0Box0530_4.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_4) (p:=(141/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(37731887849/5000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(37731887849/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000157/2000000000000:ℚ),(427011/50000000:ℚ),(148743/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_5_valid : cap_relativeHlawka350Band0Box0530_5.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_5) (p:=(141/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000000071/2500000000000:ℚ),(427011/50000000:ℚ),(427011/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_6_valid : cap_relativeHlawka350Band0Box0530_6.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_6) (p:=(141/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(37731887849/5000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(37731887849/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1996473605157/2000000000000:ℚ),(1559301/100000000:ℚ),(6459/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_7_valid : cap_relativeHlawka350Band0Box0530_7.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_7) (p:=(141/40:ℚ)) (caps:=![⟨(6555529799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(113895629/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_8 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9988527044507/10000000000000:ℚ),(471871/50000000:ℚ),(271511/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_8_valid : cap_relativeHlawka350Band0Box0530_8.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_8) (p:=(141/40:ℚ)) (caps:=![⟨(6555529799/10000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(3421680833/1250000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(3421680833/1250000000000:ℚ),(6555529799/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_9 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9965448489691/10000000000000:ℚ),(2174733/100000000:ℚ),(271107/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_9_valid : cap_relativeHlawka350Band0Box0530_9.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_9) (p:=(141/40:ℚ)) (caps:=![⟨(3421680833/1250000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(3421680833/1250000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_10 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(62437887761/62500000000:ℚ),(47189/5000000:ℚ),(148673/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_10_valid : cap_relativeHlawka350Band0Box0530_10.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_10) (p:=(141/40:ℚ)) (caps:=![⟨(6555529799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(3421680833/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3421680833/1250000000000:ℚ),(6555529799/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_11 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1000000000079/1000000000000:ℚ),(3231/12500000:ℚ),(148743/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_11_valid : cap_relativeHlawka350Band0Box0530_11.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_11) (p:=(141/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(113895629/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113895629/2000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_12 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(24975155101/25000000000:ℚ),(47189/5000000:ℚ),(6459/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_12_valid : cap_relativeHlawka350Band0Box0530_12.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_12) (p:=(141/40:ℚ)) (caps:=![⟨(6555529799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(3421680833/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3421680833/1250000000000:ℚ),(113895629/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_13 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9998463813739/10000000000000:ℚ),(135819/50000000:ℚ),(25847/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_13_valid : cap_relativeHlawka350Band0Box0530_13.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_13) (p:=(141/40:ℚ)) (caps:=![⟨(113895629/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113895629/2000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(113895629/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_14 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996927757489/10000000000000:ℚ),(271627/100000000:ℚ),(271627/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_14_valid : cap_relativeHlawka350Band0Box0530_14.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_14) (p:=(141/40:ℚ)) (caps:=![⟨(113895629/2000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(113895629/2000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_15 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9989198507013/10000000000000:ℚ),(471871/50000000:ℚ),(164077/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_15_valid : cap_relativeHlawka350Band0Box0530_15.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_15) (p:=(141/40:ℚ)) (caps:=![⟨(6555529799/10000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩,⟨(3421680833/1250000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(3421680833/1250000000000:ℚ),(2377928267/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_16 : RectangleCap := ⟨⟨(1/8:ℚ),(5/32:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(499504653963/500000000000:ℚ),(355513/50000000:ℚ),(5921/1562500:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_16_valid : cap_relativeHlawka350Band0Box0530_16.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_16) (p:=(141/40:ℚ)) (caps:=![⟨(6555529799/10000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(2879026003/2000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩,⟨(2879026003/2000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_17 : RectangleCap := ⟨⟨(1/8:ℚ),(5/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9992106307013/10000000000000:ℚ),(355559/50000000:ℚ),(164077/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_17_valid : cap_relativeHlawka350Band0Box0530_17.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_17) (p:=(141/40:ℚ)) (caps:=![⟨(6555529799/10000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩,⟨(2879026003/2000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(2879026003/2000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_18 : RectangleCap := ⟨⟨(5/32:ℚ),(3/16:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(2495706625793/2500000000000:ℚ),(588107/50000000:ℚ),(94683/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_18_valid : cap_relativeHlawka350Band0Box0530_18.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_18) (p:=(141/40:ℚ)) (caps:=![⟨(2879026003/2000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩,⟨(2879026003/2000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(3421680833/1250000000000:ℚ),(2377928267/10000000000000:ℚ)⟩,⟨(3421680833/1250000000000:ℚ),(6555529799/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_19 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(499359282713/500000000000:ℚ),(47181/5000000:ℚ),(5921/1562500:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_19_valid : cap_relativeHlawka350Band0Box0530_19.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_19) (p:=(141/40:ℚ)) (caps:=![⟨(6555529799/10000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(3421680833/1250000000000:ℚ),(2377928267/10000000000000:ℚ)⟩,⟨(3421680833/1250000000000:ℚ),(6555529799/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_20 : RectangleCap := ⟨⟨(5/32:ℚ),(3/16:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(4992418690711/5000000000000:ℚ),(588183/50000000:ℚ),(32797/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_20_valid : cap_relativeHlawka350Band0Box0530_20.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_20) (p:=(141/40:ℚ)) (caps:=![⟨(2879026003/2000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(2879026003/2000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩,⟨(3421680833/1250000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(3421680833/1250000000000:ℚ),(2377928267/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_21 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9980833344507/10000000000000:ℚ),(779619/50000000:ℚ),(271511/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_21_valid : cap_relativeHlawka350Band0Box0530_21.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_21) (p:=(141/40:ℚ)) (caps:=![⟨(6555529799/10000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_22 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2491745001309/2500000000000:ℚ),(1087411/50000000:ℚ),(37113/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_22_valid : cap_relativeHlawka350Band0Box0530_22.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_22) (p:=(141/40:ℚ)) (caps:=![⟨(3421680833/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3421680833/1250000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_23 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9964753405967/10000000000000:ℚ),(389643/25000000:ℚ),(389643/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_23_valid : cap_relativeHlawka350Band0Box0530_23.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_23) (p:=(141/40:ℚ)) (caps:=![⟨(6555529799/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(37731887849/5000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(37731887849/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_24 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(9972443830967/10000000000000:ℚ),(389643/25000000:ℚ),(471669/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_24_valid : cap_relativeHlawka350Band0Box0530_24.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_24) (p:=(141/40:ℚ)) (caps:=![⟨(6555529799/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(3421680833/1250000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(3421680833/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_25 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(3/16:ℚ),(1/4:ℚ)⟩,⟨(9949401418569/10000000000000:ℚ),(1556263/100000000:ℚ),(1086903/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_25_valid : cap_relativeHlawka350Band0Box0530_25.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_25) (p:=(141/40:ℚ)) (caps:=![⟨(6555529799/10000000000000:ℚ),(3421680833/1250000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(37731887849/5000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(3421680833/1250000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(37731887849/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_26 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(2495033563809/2500000000000:ℚ),(471669/50000000:ℚ),(471669/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_26_valid : cap_relativeHlawka350Band0Box0530_26.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_26) (p:=(141/40:ℚ)) (caps:=![⟨(6555529799/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(3421680833/1250000000000:ℚ)⟩,⟨(3421680833/1250000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(3421680833/1250000000000:ℚ),(3421680833/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_27 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(5/32:ℚ)⟩,⟨(1247880102217/1250000000000:ℚ),(471669/50000000:ℚ),(710813/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_27_valid : cap_relativeHlawka350Band0Box0530_27.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_27) (p:=(141/40:ℚ)) (caps:=![⟨(6555529799/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(2879026003/2000000000000:ℚ)⟩,⟨(3421680833/1250000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(3421680833/1250000000000:ℚ),(2879026003/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_28 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(5/32:ℚ),(3/16:ℚ)⟩,⟨(4987890505743/5000000000000:ℚ),(94281/10000000:ℚ),(1175863/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_28_valid : cap_relativeHlawka350Band0Box0530_28.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_28) (p:=(141/40:ℚ)) (caps:=![⟨(6555529799/10000000000000:ℚ),(2879026003/2000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(3421680833/1250000000000:ℚ)⟩,⟨(3421680833/1250000000000:ℚ),(2879026003/2000000000000:ℚ)⟩,⟨(3421680833/1250000000000:ℚ),(3421680833/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_29 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(4978540247103/5000000000000:ℚ),(1086903/50000000:ℚ),(941937/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_29_valid : cap_relativeHlawka350Band0Box0530_29.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_29) (p:=(141/40:ℚ)) (caps:=![⟨(3421680833/1250000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(3421680833/1250000000000:ℚ),(3421680833/1250000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(3421680833/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0530_30 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1996473605157/2000000000000:ℚ),(1559301/100000000:ℚ),(853623/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0530_30_valid : cap_relativeHlawka350Band0Box0530_30.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0530_30) (p:=(141/40:ℚ)) (caps:=![⟨(6555529799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(37731887849/5000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(37731887849/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka350Band0Box0530 : ChartReplay 64 347 31 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative283d80n64 (by decide) (283/203:ℚ) 12986470890853368157407816266077872912983291833415798529696920449754904092519685161733852337113818132989826460641168360583401407170968813925553104040376371848079884965052849863815637752851874439779274647418563321257338707186366284253289287054027777850845376275321546146198023366123886283950627899787439299799329499357789317958388747010757721585546502822257674569578708309427212093716154326071755435844643291732495413240375552224232297694244596895569857316908339683378680019085136788583091624597365978778773446525699937601582551288919923573256846365364980996971870824965294782167763564724737159602748415825970192770909134577679604335270431077037656470317344622636571027665779175651214998595160541228910863562867311652873612827635255342258045675741875495707648385726963672378128103559922827485022979250978691135577791922196636085939181845787731005067283528814864235551797292533985899967430520092213530369349098286853163335226224411994040055077194756056392812267232547048392471285394734609368521700936146873043901611499714308403448834171456227086406523075574917278665317113536359575596277867077645412017446713996591712614840096235778082590716060469284665339437773456092492065465274116817800859188049329954818157356134727802239190588667194896074454793309867478602481716463244637548071628788647028241617760657274275923460489548750917983139784578889820274663315303734632412848317524949238180621856402267507364943931946359085557411156668391090230277902511795643533993772745455383004720391835199915419248267964504646213084196559869398752216600602152422030755758285471685958918856397692411547038598011386816202224546307963843558099345976458470574872522197436180938038921333975288807720733235214678612172184618358462589485603195557427289179038624960924155766268469381792792315839715004818447601138968413786684937274890892520359639669840924753670331406615794580575484725465186137187245014207238459777891946933995667630091097741784416795750074936866443386564454661447015558402392536662152935200080123665228070685836444936113465592409544962771843920806866617783364410390840584461339199968724839847056077696089498819763956023952301662927862019320737066648159260428047177409207480320334587490710334017229219103096952402786165489019620231628556500286839104461527472856154305283373544540738123861890070142902709252496414559060439249628968993574404166560603717857599926452878801804738669676316748357531650562887827909518757133349930418725581834255558082713410044655549842051830442598840684649463053502559052507664543652065394084335644951211242012864125180128628213856035326956149737391860336695155248487091835239898536152799605624164878731112506655641482873061441943890694638649497899025186789718875611393885859850767872763432028605115238740730980041764626429662704444225026258942677969855943126404656590211961195230569665108272633596314141188249706894624950493133049248868976747485714937015939274873579722092318284570830713596492783736867098738631138466798567810382016061992560962378429558073446289507654237737617055332343325690265385240434104845533265900475782922480048418672766005810044766624088725709230619142859671251819323823792818441668742100614010950598622503338454739741781898513367557298885712536791462278046862875119980189271222477124896580352840766676362831974270207781219469864992348674680032700779829634611626731954052289703145089480656259566714838897150848113391901567757678947056587658525170934183131318288863642632490753411965454489852282492515963768527503063150806584309438323299816788036520651830423854244610972346184301901007787326934725719558458936337196729785708227563637164407328563403619653773883443313066700734870315196063287597793643844165675410139408541042861866999998595029299676535667854734664907649977707132278098058765777783031846428130239981342284157363530723417395785341768660593735145160224174424925524142078278605475971391562107627171286333333306087700661298026175562419803936428571243042906383281899379804203741928584649565737042525227976212559719446914713860072258214116900175947139209959227669411793881454809010762985604693124761621236111832214741977684745867038074993873908922351776063265041582838559847697407721158871667686320115571125295794545563324400647286186938047239107971715401504452851378407096633775870641156523287437506371211709581624557258599900072700995149279906405933924692421197528060353951571670390013063181221992543324469037379237783933997747418195622207349545279593630829178328327901255450206637994010582099487205304582103594764398232163252748684949122808633811909609621869126082688660666653679857154872984016932235977604379965698806597522149985653576640789722610086377590215568453049702917890329487209917664659878645175142254135802534805454111423431109710054179427671594963049194699488112120781668209241400501867484458424861894925250828528102242695104614463843721527986030403563798241355843752602482797825215180867211964565538107057563727758169656168640251360989506726112733577341909789006237714442597217501779584471995378398790344286854924184202240590721007560514562848131234778596101682751804040122301539982761329726907089278172170925241441675156400137173264054673539202863053275782192657355125726460781381437524162898925801553391626362885991187227183742632041641971040596287477092957279299815568232302059669476548549324146406784830479173143512903942860031961676117104483985991624966010945398795586100769190759420887621214322082706298846246891216781511668207208060177105331572232309564234253196617831320225020309716244401991263570776642201859170462357680372579333077931653119793790478210227916487785146732542532317238259763314685044843774229146487423477968571796863095241730991651981761252152158782147126265026963345294093607079472177193569049021539339643522475552133202665705848139479609773970192910211690586358048982932337102345354321033555325687458629902170033593214860971804911196951401864736790923297297546082605692496521043851017746476719922188500309297507101071357647608596863476608733984652819037868617051561296743857054626380641565081634694025301143152326083738906499452144472022007518282442653118011808048543119364436075429268236953561173872142060951686335903502532526193262270898283914195902184676901935992067106478662628375882818696485484575286629433030285258410622793876025941028776441115925911172156760637153561202751048135070296950002634569718258112217559997101189515234011476368581672317182025808208818357501815529808040110924777822404941441984492772023946559542926504247302006504851848076692779919512256950466241654947684374812990326885295079547916658591076169251707531985793774242725862552500416503902710540023365080145772617736389127049401936698490159283331385676931339906470054822785520195853716223711967956938691879129793311825463485152478350139662471149603917356057776363241456408952449622280872648776747586169161787190621956530391185422638526804204862613605801660732319146605983414749960954148689033129599659265430765046946865472100979743749793664585005119265731702935837285036060338316664763430668597441526960803947622738264340718215117393055779487081037601661418064131240886961040914744474884888692051045960207683168292092642980921635395378111026330036663418663826527733503898049444901506364143075684371509244865163588276184149956308957227977873475152111801652757755699642652876603437855496561874514682701815690872320979495602005438363678875814095713811010901346980240465441041572874440056722821401833005960182611588576148079059127837302073036914853106898319748978429943239251958801530397308855408670964345983367452432961388014420501751812876162928347264671607021785285285880081228217921619321610604141124823813325021634184318938233718068401898809840934855719683483284635445907162272009983063853955734753993063594559821355614195993837078086969673572005718887459439505793341756022414929003003968477636055751776750617188400499319701830858861775892729217683461519280348267534846454922012181219255021955175945880648249278188196533647516582245317826408517797211226413868204451890748330482073960981903657740693182582458533037890011552511827263027069811857504017004753018560925110060622277252878584796887201038836989226034438567721241888278741759739074278970828263409188882463516469150291957376390567343970588265242468875826630850969674634729239433848439159184330392311813828806367672882100536402141077670407654821141411507454768399639260392943529905522072612421033765792729766513318000241572211603327243329179285087235114079446761735887530199200902646312290792223695483995159242761319987504176632055643757670807403702532120154809487096340684560760650911518051248766270741361635293747662188565098944355294600228364947163357944005813632440491956019127423010469518680748458651361763059240171263514097587576381899757401921995352528306688143027464843872804902575819110223344340956265175807351027607077159468481247171246478873153245355588602598663311434662930169567329846060670830811334807582441719669574675686210797571959764251826299933664307629309922548247544039710565664831396279599009806198932725143898229631530791326960410550 j.val
  caps := ![cap_relativeHlawka350Band0Box0530_0,cap_relativeHlawka350Band0Box0530_1,cap_relativeHlawka350Band0Box0530_2,cap_relativeHlawka350Band0Box0530_3,cap_relativeHlawka350Band0Box0530_4,cap_relativeHlawka350Band0Box0530_5,cap_relativeHlawka350Band0Box0530_6,cap_relativeHlawka350Band0Box0530_7,cap_relativeHlawka350Band0Box0530_8,cap_relativeHlawka350Band0Box0530_9,cap_relativeHlawka350Band0Box0530_10,cap_relativeHlawka350Band0Box0530_11,cap_relativeHlawka350Band0Box0530_12,cap_relativeHlawka350Band0Box0530_13,cap_relativeHlawka350Band0Box0530_14,cap_relativeHlawka350Band0Box0530_15,cap_relativeHlawka350Band0Box0530_16,cap_relativeHlawka350Band0Box0530_17,cap_relativeHlawka350Band0Box0530_18,cap_relativeHlawka350Band0Box0530_19,cap_relativeHlawka350Band0Box0530_20,cap_relativeHlawka350Band0Box0530_21,cap_relativeHlawka350Band0Box0530_22,cap_relativeHlawka350Band0Box0530_23,cap_relativeHlawka350Band0Box0530_24,cap_relativeHlawka350Band0Box0530_25,cap_relativeHlawka350Band0Box0530_26,cap_relativeHlawka350Band0Box0530_27,cap_relativeHlawka350Band0Box0530_28,cap_relativeHlawka350Band0Box0530_29,cap_relativeHlawka350Band0Box0530_30]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka350Band0Box0530_0 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4074580941391806539612766849718995688796574761571554046259102573304310646702012103535624691791123916359951352131298844799777136751254379520388424977380251515929558474201448403550085995921641291481249213892643674920175301318737816485715019903328385 (-38599666561001189721507/8225000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_1 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4074538484893659996523676208054980775568707746159756824531702508333782632253870584397775876780866910793250663941641150958055416197570524020368036332155262074930137501891245252962891904647390453385923744830585218259083711811644876970729518249447553 (-19299632241020673023613/4112500000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_2 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4074667000453080800571156597908248883620772505298321110354412429420905622123907512750053405966800000246823494534605617083028205484823976078445999285413704852589505233547499307264424158662773439383652089835180000697886063946598978691266718922952833 (-19300241023747404737637/4112500000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_3 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4074666818124561228910292268501164546806736727392237582112020389704639864460907479778507604304022923715085944069116770563022070225152266690260874754485710591789558224764501812706176678042471565579858441243785416396581890028888607921895800425762945 (-2412529993492677824253/514062500000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_4 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4074866545994370568412847221205291801700868011565613737445636093054679732466316424176744414740448388208508623745188570796550185564365105103236495536006707461346308795280906259909347292287138597485406976481148968619316960374351305294740906558259329 (-38602371882354321533733/8225000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_5 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4074813358160495792143925376619310032761827013079613526912633301564871744802115667428344658489262158738810525895792432114803549907733963624250991861670540713644574874298495440511974890314364021232537720162764935251942778619091257037010052508635265 (-77203735462293394161507/16450000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_6 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075001703521293335163762706935328250014917158158186950902728550637727287261089591497901775033536320569903022119816562745771380557989496799976974117504631258790404368748030924499144104165035579878325631929091521231789751902795185965580905566544001 (-15441461084097558891/3290000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_7 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075001547239705417317170491721757096253925566028385116432215666395638420371408188126065114540606452720461282446550737865460851024585293472614136901112161136981349293005277679791020757338627160144680043083543577455713380645114085776323799997980801 (-9650912807266437488613/2056250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_8 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075580752852767798670589022570071477389791926906793509165670859988911010238361814329335923506812377740424641520239906439344147905562487323456036430783004545026147861118678075962740634459036471527089703240085892923896434629538819650028141716349057 (-15443655180875084061/3290000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_9 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4061053155017238438254527015091210334979930278130987536634903684615847680904500259438953836224793263771909418410591529178305083343050579679627869680113543754034620893404354781953983713870127628032790535385785128166409618973455128263785101210779777 (-384715140399975046889019/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_10 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4074387152222351203542133449808991470126784627137458314360750155114436873462479727480870494885188152414371246668200614139475397807177860363775456160852192284073402064051094929505129547038319961332343429210117922530106584138834575085554110507643011 (-77195663293819792894521/16450000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_11 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075533503719247417963695378043530159273926675274565025086721889736957509625366948915991433758832746973467390276195945302901273147790772460498384674187274650422943428203118212919402182298230871217215767044979085679575418352115422157227712150790408 (-386086914217512132938427/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_12 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4074371524063523889426287506544015988205040368122060381761189140493498572769529114965994480190998402842831326034629368539288547365924261477950360143535082972086586464660266161849388360712894493250245238306844586917624933405820856262423898000564352 (-77195365886729020851507/16450000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_13 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075763628357975403080652241347857972007834827997669964783790633499303760422415893973544510724322398711168672795982980669315180494277108335098389568413620921995224316093673097637590869732097236248686206537600593686521031346165683389758722679005442 (-77221741238428795446507/16450000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_14 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075666655632454124635915109898269593792241946855214405360929409856502159136230916346604138934600826724908276245839757165502019326260719916642167947113585860702784432758171702490315632436735480441876575015224438922476561844067566623498048825192579 (-38609951799834470288733/8225000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_15 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4074917676120666839370129838212620200859254285438248999567736766260002014597860259126980028035520943971986170821452508166500330112909702403477309776678894621129617828703238064586772200975387250513020416068523012574847353364006169892861350790586632 (-386028566492816101147827/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_16 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075760320397690209785056149024843927180862185827731479848218500708905144789206613634997461436012829036160661614804648543472465831513142376956321380341202192569326077929088888146444098733527793054359512129717909827026424777089107444343514682384648 (-193054193689606673801973/41125000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_17 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075524491480990020274164743063582823536570466962226774916998959192094646363173339021107169351888414934510210162495972921364151311222075724322769562304498522028687276066955301011876728539687473498385872898476447722816717107338931969637488406847752 (-386086048207923241583757/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_18 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075637066318407668139010602762150244901882202723784311049551287406757508736574079253640266146551541380112965277563947727742953328664469735483896177609413643055431393912620423772895796426164072559859270682794343925858766386300615086650661828145283 (-48262088898957064413669/10281250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_19 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075659779242570095584437067920916194545463136382576931485302505205414152687779705205122288872856961060119490135619906383788734285698329545988494744820418894074589834331223219732327429540401549263889787790532665979361723359835440262775493161410832 (-96524715508468871251653/20562500000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_20 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075650767004313134635464792444441850022532038276811529452941417320895986173964125005960819061967928194490201839913073849853118805310796460962456331706535103137160775752896376511453009821757157973149996846188736333306492984535768583212357810938130 (-96524502533973619958031/20562500000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_21 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075661941137873985969258367906276250180844281081709903713840177913837720363562207861821372837313554652584310774897962201662539286160450514776164266241863931672510278683926140756265652168099894264055479523178928110550814940594490095893593011020051 (-15443962893602041557/3290000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_22 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075460181607416639860984802562728788048703812498239314955653460083929544725185933435406037092736277675956307612430158545496307174950859713680961326448880095363464029819513697596971350781633140215164913539586682488424934440590293491819829554864403 (-386079965274870700064709/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_23 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075755605903110726710190961766950483997559614148582679995558262316576062846830143520640905438937520083723724062914470787913488814573744703170747298757537254818210711969953417017271626171562881944048329341658404712204103513112991983472503226917128 (-386107946206148274723561/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_24 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075271159026403351434023008875073149576677133500862528803106026345401122286422322390210314881749724686673814774991528308030779670106337866665168538309751478643283634844356169321143393152454920721092022893969910311191614136328892137161751332360320 (-96515511838972110340509/20562500000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_25 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075397226174275495894842883350317385339711401008873913739155348101887150139559095089857770248902919713106878838700181996873263811293665951790643363527885049983209206028734952747846297991227102000017492421314419177784623695861453715616312553660693 (-96518499926263014071259/20562500000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_26 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4074011216861765460605612071300683819164994133294702657648267865054024507650549953014516161834611174704604704750996499096057252160740425118332065914030862195914107399915754243730783136352678770350629332081395203290232134602014365000280999592800387 (-77188537872345643050411/16450000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_27 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075733023213605811094110748773244072161711507749709387530670699636525634681619929181925363571502777896506213758891064346731926764240640941067564376910409296476024869736211557594475488676349955608458145014075774421742463712446602908343878709960968 (-386105801559293108298357/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_28 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075477945614616592845466793452893761272037779098097460966932993620309724368603926656287730707766413995835846054690085868790989384023768461881050231546438823387278753093251201949348466597948043748507536670849450703411271242663971631445491798008072 (-386081639952197915316243/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_29 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075265663123882872385352548518887537692836240654177516226063858218612679314704728996105927789176521173785436779349442483700894913560833377988202898711538843221809904409861549596666808990042916251480666576235129497096581746072417742964422169858179 (-386061530484684311858757/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_30 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075747531354383558846828300200406342371002803766948808667009081537995633074130545073646923150815963207486186191160120926820711014880079822186320380857527703771996774990412811559349736826437316172080923124904010083584741350537944888101394906636563 (-19305359021911888332363/4112500000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_31 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075637040271476429282267781317061472131060846497589742464581329856369053959476662707072292144542815147296643615869786322021551325900076202797798098259824509977675245868267951010904643988200025775242013953858189363828284044284227766709918620475667 (-19304835799913240329863/4112500000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_32 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075367194062395471347821282734715740005687771913078593018350713706760711098380806373783182955352142198496313662046535413779443442824125256566639756779820194131974661276267118907030127433610470927474808835561970138340035161045530712077679478132867 (-19303557546151343290383/4112500000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_33 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075710362383307138442043194166417645204975651313361514732128090253385076750752286002208557691254757625990174228066970068655485515690231453038974947802918782926843196936686236397911717767587097513222578721967352481517168078408255563821244222562568 (-386103659114363138898357/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_34 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4072594888921131573338519490880223569134033269098232940809159948119836536176409615620094399358245458275196490150885114468444259536178959160663523036962962618322588100315461400896059826535584340696348445810927516208872633917509674869923710616293507 (-385808517942295367343153/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_35 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075053953665638869083019146580170381391205773283680545640618942920908616714711234693144651735756371340995605808056366714400139555457198938034941878895242099954995952260013849360260209374051903306680809595149386831494129345114448928513876678824064 (-386041475077721116951761/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_36 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075334140506476655992184111811187445354204123111251152125852860634960600353287385995350734728660847319153836866064195460420282600427270496153920998926509577784648129327567210990108203486285649445409437210506141221496821555181692545904385044013333 (-19303400833951394716113/4112500000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_37 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075751646769541224360673834285232656312014307848611880667578032629628982930953393462105005999021920364478684416294639998919198518452590907230280216513423907691021294899166296299969184761417473247256541452392715882828391225913422418425194413133954 (-386107571751774722237817/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_38 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075759174332709840672620342478748838733558963548021206378735008646209095648214930068187362878281086901209463541087464616466134887086629550092610256614367722342422834870473682700252726058263607894824686468216420722145878373657531995475580835356952 (-96527069594675802404403/20562500000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_39 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4070306223201702610853034728888483220554668842471447073852705598001170258210905411819448795735203387290498891396409713385238476041490305669478235366504761351240675084571251681264042932698773544383962389770503556430369508088417506435364165197009026 (-19279585702108245889863/4112500000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_40 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075727240794839890541495478348425673536919994623492049884175051433125668521200354255533907399922327185657291998339166349441878500343780098722268988007226165036771018947189692298871125851516674113144387017921127437583875087786163985115343038062722 (-386105268564599186977971/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_41 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4071914751448977765767457654097862417846090516239750691079455433100196297870121482817398925006586000728644432067594168137652359088445900499584555908933917989905646820492297200719789096801719356569942162381680942882527320862706156373526129400045698 (-385744086183171413083647/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_42 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075687154567448162895645309952871260229481064963453076035277656990174416205404080103470037663792487125680200679861676453060070162747189966232263951220281956157480668324073911448239998233148915813174569911098709191237257942348397862954162310455426 (-386101456869220372011699/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_43 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075539572654257947952462115159715430445524659644918783382055831784716173559458107045431345930896162309590128608419295587424293193302312988458997807645858626988029173625749473357098725179576344003715032128498127596229437368155983906573763872051330 (-386087485639563082256247/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_44 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075478336318587445386041352210918509852746467266733438689176338764659958288643260101379674100350820076534610200205614357689804535690238524853371650186593833042115503090555977449047842290519807019322224956537095404400190898728427288157432941150338 (-12065052314209210287423/2570312500000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_45 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4074317685056364608574165213870462549163818107696487436958658810589657010783907756329490194415137168155621707036183639798232140436553021462086913513438250964602152635524120090432757150045985666241343753955073771313424531083386388299319077069373570 (-385971729371860987616403/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_46 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075635060704691650088669827976084347251254239058647587590045532989721886392889114886771278111074376758955531401361114501261198166373430515584898793862375556106859380375206765922367541914358563683664354882401805087209985309448594996583322570776706 (-386096526157380852798357/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_47 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075059970506787564034228030202027941438204258646367047834989494454946669147311124542781233819644917183851351170560684912893073291304809006145576174485061593969144081378619819359267401115229545457786559464771697230701439464713480230704392705626240 (-386042042244652911934959/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_48 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4074912128124282868099478322825261823774610406576076892395568422810149057472275072036490550592652905259436444245658162972489964817831285099579320410982514723000611877573516608748054271027993112446120138119675160343919120332781908314739161528389762 (-386028051169312370522853/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_49 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4071361618814225297583111083544990773707970520529827853008571131123058288551114242752556708567521960993453509841815540679875675784691862789163278802965345062762637045140871949778967656633794974856929229921968891785794227944604656827901121799299202 (-96422923722644072524569/20562500000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_50 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075761935307436397361897021255807760724316283351895119886636865140539787897328224850224181262634576387933315112663859944401468930707179993021350570837778101233878938106806945730553529579741797101518540593872511252377748060659725047220122431508610 (-96527138309002220829951/20562500000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_51 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075702235740717013858454957785249405958899520926700387343326177430281941106661562566505035337694379366706992480331393571880494416813889526069094387418706183980453485388442482028420976976906816678817582531276009033545535419780089327596076587577474 (-386102890092557767110837/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_52 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075571662473716707383281351734963087992909205200297987632672417971358159783738455101078190519729923744665934599084783698325870177165572009589624899738322640306622633807338108942084274844934672204491233818630049121308866856977565506037167830356098 (-193045259266227335310729/41125000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_53 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075412776192308506297940652848304142818889272037935685042038135230805123707843398407220913459004945347434348349559500191058764819725436116423545104570478185504044834518251371491292455380250975232509286671283220543990716396535127937790572395258139 (-1508107304988745912119/321289062500000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_54 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4074800178413218418063444773059926837737536957899035607992446030950162867956937686002641110319958607965842712036126723236508007239526257163449936375850582740393097226572181075453373433390264489183522816499817068576857088224656752109944499535507586 (-386017438717814981744571/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_55 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075650793051244440843542083016230553035487879440824419280891717275265490543045108419665326289387285355275078462347027193921760255835519779710955787430894303874019320696065729985560748214858882067525056950169521503504316237356990774226630790844546 (-386098017104641620776643/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_56 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4073331313811994489701092496300926098484558382568011078334877187339326312443926861275737780350197164922777233728791884609622718795951803503952120688199949470078818332742571696843638687149591587665931296705275807151339896219945483108003503338971418 (-96469570598324423654949/20562500000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_57 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4074951406896801488348921097684518310678683684596046536855810878138547585343392158754085124102488826091109566274857346248670860845053496940304253127378714502565551061872806469381457575068449394650905283948862550583509735144602242033957801453703296 (-193015882073008448216253/41125000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_58 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075074634929152857877140242487645038441339138490789287482477882057292117516050242414417901819211446617683984891146385918292181833163027044913558883492812605234405956121263807780566496633816872526994234145226156844545513321046664014813773388275842 (-48255428738974003510287/10281250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_59 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4071791106665724603944180736951929337785263096896705641598733351266549069319152439121435246291299770124596978425896312571126213980161756185545955731579677958595895677840472414776692754922655334115270070319628022107080589779948633819648646201667714 (-385732375189237328728779/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_60 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075564603755313519638736747464826629979340413488030353222008018834332625634829148668392096950163962054431479477466414764917339750971559103834220556034111616211909024728140272782558573984016937820901736134888679722140205103817581101467482903830814 (-77217971119050926588493/16450000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_61 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4074292784189966593650458283806575838807105821844330361889526209567951930688081981700079946225939617176648868860895907264469487011148013493331932297669525433707365565707423807918471752568844604303196963428810831011381160832957808747453936928055554 (-77193874412784562731507/16450000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_62 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075194476860425082601087468927608177384848130161846246625397378561184243248038540945299980844992612664103662612568335324879654589844937660000011638766331189278473386109053863740506553059218680338548464819647288774922560876619879662772863154282754 (-77210958545499878558493/16450000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_63 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4074429035688007332301935574410014323002579583338058275880990684386895595672676385289072837181547215717524751715049264647910298465316237916286595556901723480131625251449524306630277403106705035264268763901085347774265472217078527478680880042500375 (-7719645553522587669/1645000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_64 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4075266105921716135338754199120465389582446965790312354494417585946518121487298898690312106352677090751988715451413821274550497265806219445213019228264448301883560442321593442880070496440659772324546347795874757138991825041130884334426121116344599 (-386061569358187835258169/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0530_65 : ReplayLeaf 347 31 := (decodeReplayLeaf 16 4074984877203623015715543385916097092034318637882255639285103371608386916156995841847169680889004379230172057961427683207839644248913207556498825652041728530818999333296794844251724721180468653596282941155063279022637119936609288552129477513077022 (-77206986319786907588493/16450000000000000000000:ℚ) true)

private def tree_relativeHlawka350Band0Box0530 : ChartTree 347 31 :=
  .split 0 false
    (.split 2 true
      (.split 1 true
        (.split 1 false
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka350Band0Box0530_0)
              (.leaf leaf_relativeHlawka350Band0Box0530_1))
            (.split 0 true
              (.leaf leaf_relativeHlawka350Band0Box0530_2)
              (.leaf leaf_relativeHlawka350Band0Box0530_3)))
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka350Band0Box0530_4)
              (.leaf leaf_relativeHlawka350Band0Box0530_5))
            (.split 0 true
              (.leaf leaf_relativeHlawka350Band0Box0530_6)
              (.leaf leaf_relativeHlawka350Band0Box0530_7))))
        (.leaf leaf_relativeHlawka350Band0Box0530_8))
      (.leaf leaf_relativeHlawka350Band0Box0530_9))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.split 0 true
                (.leaf leaf_relativeHlawka350Band0Box0530_10)
                (.split 0 false
                  (.leaf leaf_relativeHlawka350Band0Box0530_11)
                  (.leaf leaf_relativeHlawka350Band0Box0530_12)))
              (.leaf leaf_relativeHlawka350Band0Box0530_13))
            (.split 2 false
              (.split 0 true
                (.leaf leaf_relativeHlawka350Band0Box0530_14)
                (.split 1 false
                  (.split 0 false
                    (.split 2 false
                      (.leaf leaf_relativeHlawka350Band0Box0530_15)
                      (.split 1 true
                        (.split 2 true
                          (.leaf leaf_relativeHlawka350Band0Box0530_16)
                          (.leaf leaf_relativeHlawka350Band0Box0530_17))
                        (.split 2 true
                          (.split 0 true
                            (.leaf leaf_relativeHlawka350Band0Box0530_18)
                            (.split 1 true
                              (.split 1 false
                                (.split 0 false
                                  (.leaf leaf_relativeHlawka350Band0Box0530_19)
                                  (.leaf leaf_relativeHlawka350Band0Box0530_20))
                                (.leaf leaf_relativeHlawka350Band0Box0530_21))
                              (.leaf leaf_relativeHlawka350Band0Box0530_22)))
                          (.leaf leaf_relativeHlawka350Band0Box0530_23))))
                    (.leaf leaf_relativeHlawka350Band0Box0530_24))
                  (.leaf leaf_relativeHlawka350Band0Box0530_25)))
              (.split 0 true
                (.leaf leaf_relativeHlawka350Band0Box0530_26)
                (.split 1 false
                  (.split 0 false
                    (.split 2 false
                      (.split 1 true
                        (.split 2 true
                          (.leaf leaf_relativeHlawka350Band0Box0530_27)
                          (.leaf leaf_relativeHlawka350Band0Box0530_28))
                        (.split 2 true
                          (.split 0 true
                            (.leaf leaf_relativeHlawka350Band0Box0530_29)
                            (.split 1 true
                              (.split 1 false
                                (.leaf leaf_relativeHlawka350Band0Box0530_30)
                                (.leaf leaf_relativeHlawka350Band0Box0530_31))
                              (.leaf leaf_relativeHlawka350Band0Box0530_32)))
                          (.leaf leaf_relativeHlawka350Band0Box0530_33)))
                      (.leaf leaf_relativeHlawka350Band0Box0530_34))
                    (.leaf leaf_relativeHlawka350Band0Box0530_35))
                  (.leaf leaf_relativeHlawka350Band0Box0530_36)))))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka350Band0Box0530_37)
              (.split 0 true
                (.leaf leaf_relativeHlawka350Band0Box0530_38)
                (.leaf leaf_relativeHlawka350Band0Box0530_39)))
            (.split 2 false
              (.split 0 true
                (.split 1 false
                  (.split 0 false
                    (.split 1 true
                      (.leaf leaf_relativeHlawka350Band0Box0530_40)
                      (.split 2 false
                        (.leaf leaf_relativeHlawka350Band0Box0530_41)
                        (.split 2 true
                          (.split 0 true
                            (.split 1 true
                              (.split 1 false
                                (.leaf leaf_relativeHlawka350Band0Box0530_42)
                                (.leaf leaf_relativeHlawka350Band0Box0530_43))
                              (.leaf leaf_relativeHlawka350Band0Box0530_44))
                            (.leaf leaf_relativeHlawka350Band0Box0530_45))
                          (.leaf leaf_relativeHlawka350Band0Box0530_46))))
                    (.leaf leaf_relativeHlawka350Band0Box0530_47))
                  (.leaf leaf_relativeHlawka350Band0Box0530_48))
                (.leaf leaf_relativeHlawka350Band0Box0530_49))
              (.split 0 true
                (.split 1 false
                  (.split 0 false
                    (.split 2 false
                      (.split 1 true
                        (.leaf leaf_relativeHlawka350Band0Box0530_50)
                        (.split 2 true
                          (.split 0 true
                            (.split 1 true
                              (.split 1 false
                                (.leaf leaf_relativeHlawka350Band0Box0530_51)
                                (.leaf leaf_relativeHlawka350Band0Box0530_52))
                              (.leaf leaf_relativeHlawka350Band0Box0530_53))
                            (.leaf leaf_relativeHlawka350Band0Box0530_54))
                          (.leaf leaf_relativeHlawka350Band0Box0530_55)))
                      (.leaf leaf_relativeHlawka350Band0Box0530_56))
                    (.leaf leaf_relativeHlawka350Band0Box0530_57))
                  (.leaf leaf_relativeHlawka350Band0Box0530_58))
                (.leaf leaf_relativeHlawka350Band0Box0530_59)))))
        (.leaf leaf_relativeHlawka350Band0Box0530_60))
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka350Band0Box0530_61)
            (.leaf leaf_relativeHlawka350Band0Box0530_62))
          (.split 1 false
            (.leaf leaf_relativeHlawka350Band0Box0530_63)
            (.leaf leaf_relativeHlawka350Band0Box0530_64)))
        (.leaf leaf_relativeHlawka350Band0Box0530_65)))

private def supportIndex_relativeHlawka350Band0Box0530 {n : ℕ} (start : ℕ) (h : start+n≤347)
    (j : Fin n) : Fin 347 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka350Band0Box0530_through64 : ∀ j : Fin 64, ((model_relativeHlawka350Band0Box0530.support (supportIndex_relativeHlawka350Band0Box0530 0 (by decide) j)).witness).Valid supportGridRelative283d80n64 (283/203:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka350Band0Box0530_through128 : ∀ j : Fin 64, ((model_relativeHlawka350Band0Box0530.support (supportIndex_relativeHlawka350Band0Box0530 64 (by decide) j)).witness).Valid supportGridRelative283d80n64 (283/203:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka350Band0Box0530_through192 : ∀ j : Fin 64, ((model_relativeHlawka350Band0Box0530.support (supportIndex_relativeHlawka350Band0Box0530 128 (by decide) j)).witness).Valid supportGridRelative283d80n64 (283/203:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka350Band0Box0530_through256 : ∀ j : Fin 64, ((model_relativeHlawka350Band0Box0530.support (supportIndex_relativeHlawka350Band0Box0530 192 (by decide) j)).witness).Valid supportGridRelative283d80n64 (283/203:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka350Band0Box0530_through320 : ∀ j : Fin 64, ((model_relativeHlawka350Band0Box0530.support (supportIndex_relativeHlawka350Band0Box0530 256 (by decide) j)).witness).Valid supportGridRelative283d80n64 (283/203:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka350Band0Box0530_through347 : ∀ j : Fin 27, ((model_relativeHlawka350Band0Box0530.support (supportIndex_relativeHlawka350Band0Box0530 320 (by decide) j)).witness).Valid supportGridRelative283d80n64 (283/203:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka350Band0Box0530 : ∀ j, ((model_relativeHlawka350Band0Box0530.support j).witness).Valid supportGridRelative283d80n64 (283/203:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka350Band0Box0530 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka350Band0Box0530_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka350Band0Box0530 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka350Band0Box0530_through128 a
    rwa [hEq] at hValid
  by_cases ht192 : j.val<192
  · let a : Fin 64 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka350Band0Box0530 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka350Band0Box0530_through192 a
    rwa [hEq] at hValid
  by_cases ht256 : j.val<256
  · let a : Fin 64 := ⟨j.val-192,by omega⟩
    have hEq : supportIndex_relativeHlawka350Band0Box0530 192 (by decide) a=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have hValid := support_relativeHlawka350Band0Box0530_through256 a
    rwa [hEq] at hValid
  by_cases ht320 : j.val<320
  · let a : Fin 64 := ⟨j.val-256,by omega⟩
    have hEq : supportIndex_relativeHlawka350Band0Box0530 256 (by decide) a=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have hValid := support_relativeHlawka350Band0Box0530_through320 a
    rwa [hEq] at hValid
  by_cases ht347 : j.val<347
  · let a : Fin 27 := ⟨j.val-320,by omega⟩
    have hEq : supportIndex_relativeHlawka350Band0Box0530 320 (by decide) a=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have hValid := support_relativeHlawka350Band0Box0530_through347 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka350Band0Box0530_0_valid : leaf_relativeHlawka350Band0Box0530_0.Valid model_relativeHlawka350Band0Box0530 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka350Band0Box0530_0 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_1_valid : leaf_relativeHlawka350Band0Box0530_1.Valid model_relativeHlawka350Band0Box0530 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka350Band0Box0530_1 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_2_valid : leaf_relativeHlawka350Band0Box0530_2.Valid model_relativeHlawka350Band0Box0530 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka350Band0Box0530_2 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_3_valid : leaf_relativeHlawka350Band0Box0530_3.Valid model_relativeHlawka350Band0Box0530 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka350Band0Box0530_3 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_4_valid : leaf_relativeHlawka350Band0Box0530_4.Valid model_relativeHlawka350Band0Box0530 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka350Band0Box0530_4 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_5_valid : leaf_relativeHlawka350Band0Box0530_5.Valid model_relativeHlawka350Band0Box0530 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka350Band0Box0530_5 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_6_valid : leaf_relativeHlawka350Band0Box0530_6.Valid model_relativeHlawka350Band0Box0530 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka350Band0Box0530_6 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_7_valid : leaf_relativeHlawka350Band0Box0530_7.Valid model_relativeHlawka350Band0Box0530 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka350Band0Box0530_7 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_8_valid : leaf_relativeHlawka350Band0Box0530_8.Valid model_relativeHlawka350Band0Box0530 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka350Band0Box0530_8 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_9_valid : leaf_relativeHlawka350Band0Box0530_9.Valid model_relativeHlawka350Band0Box0530 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka350Band0Box0530_9 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_10_valid : leaf_relativeHlawka350Band0Box0530_10.Valid model_relativeHlawka350Band0Box0530 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka350Band0Box0530_10 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_11_valid : leaf_relativeHlawka350Band0Box0530_11.Valid model_relativeHlawka350Band0Box0530 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 0 false false) leaf_relativeHlawka350Band0Box0530_11 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_12_valid : leaf_relativeHlawka350Band0Box0530_12.Valid model_relativeHlawka350Band0Box0530 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 0 false true) leaf_relativeHlawka350Band0Box0530_12 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_13_valid : leaf_relativeHlawka350Band0Box0530_13.Valid model_relativeHlawka350Band0Box0530 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka350Band0Box0530_13 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_14_valid : leaf_relativeHlawka350Band0Box0530_14.Valid model_relativeHlawka350Band0Box0530 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka350Band0Box0530_14 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_15_valid : leaf_relativeHlawka350Band0Box0530_15.Valid model_relativeHlawka350Band0Box0530 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka350Band0Box0530_15 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_16_valid : leaf_relativeHlawka350Band0Box0530_16.Valid model_relativeHlawka350Band0Box0530 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka350Band0Box0530_16 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_17_valid : leaf_relativeHlawka350Band0Box0530_17.Valid model_relativeHlawka350Band0Box0530 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka350Band0Box0530_17 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_18_valid : leaf_relativeHlawka350Band0Box0530_18.Valid model_relativeHlawka350Band0Box0530 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka350Band0Box0530_18 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_19_valid : leaf_relativeHlawka350Band0Box0530_19.Valid model_relativeHlawka350Band0Box0530 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka350Band0Box0530_19 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_20_valid : leaf_relativeHlawka350Band0Box0530_20.Valid model_relativeHlawka350Band0Box0530 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka350Band0Box0530_20 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_21_valid : leaf_relativeHlawka350Band0Box0530_21.Valid model_relativeHlawka350Band0Box0530 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 1 false true) leaf_relativeHlawka350Band0Box0530_21 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_22_valid : leaf_relativeHlawka350Band0Box0530_22.Valid model_relativeHlawka350Band0Box0530 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka350Band0Box0530_22 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_23_valid : leaf_relativeHlawka350Band0Box0530_23.Valid model_relativeHlawka350Band0Box0530 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka350Band0Box0530_23 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_24_valid : leaf_relativeHlawka350Band0Box0530_24.Valid model_relativeHlawka350Band0Box0530 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka350Band0Box0530_24 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_25_valid : leaf_relativeHlawka350Band0Box0530_25.Valid model_relativeHlawka350Band0Box0530 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka350Band0Box0530_25 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_26_valid : leaf_relativeHlawka350Band0Box0530_26.Valid model_relativeHlawka350Band0Box0530 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka350Band0Box0530_26 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_27_valid : leaf_relativeHlawka350Band0Box0530_27.Valid model_relativeHlawka350Band0Box0530 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka350Band0Box0530_27 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_28_valid : leaf_relativeHlawka350Band0Box0530_28.Valid model_relativeHlawka350Band0Box0530 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka350Band0Box0530_28 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_29_valid : leaf_relativeHlawka350Band0Box0530_29.Valid model_relativeHlawka350Band0Box0530 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka350Band0Box0530_29 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_30_valid : leaf_relativeHlawka350Band0Box0530_30.Valid model_relativeHlawka350Band0Box0530 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 1 false false) leaf_relativeHlawka350Band0Box0530_30 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_31_valid : leaf_relativeHlawka350Band0Box0530_31.Valid model_relativeHlawka350Band0Box0530 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 1 false true) leaf_relativeHlawka350Band0Box0530_31 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_32_valid : leaf_relativeHlawka350Band0Box0530_32.Valid model_relativeHlawka350Band0Box0530 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka350Band0Box0530_32 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_33_valid : leaf_relativeHlawka350Band0Box0530_33.Valid model_relativeHlawka350Band0Box0530 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka350Band0Box0530_33 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_34_valid : leaf_relativeHlawka350Band0Box0530_34.Valid model_relativeHlawka350Band0Box0530 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka350Band0Box0530_34 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_35_valid : leaf_relativeHlawka350Band0Box0530_35.Valid model_relativeHlawka350Band0Box0530 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka350Band0Box0530_35 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_36_valid : leaf_relativeHlawka350Band0Box0530_36.Valid model_relativeHlawka350Band0Box0530 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka350Band0Box0530_36 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_37_valid : leaf_relativeHlawka350Band0Box0530_37.Valid model_relativeHlawka350Band0Box0530 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka350Band0Box0530_37 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_38_valid : leaf_relativeHlawka350Band0Box0530_38.Valid model_relativeHlawka350Band0Box0530 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka350Band0Box0530_38 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_39_valid : leaf_relativeHlawka350Band0Box0530_39.Valid model_relativeHlawka350Band0Box0530 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka350Band0Box0530_39 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_40_valid : leaf_relativeHlawka350Band0Box0530_40.Valid model_relativeHlawka350Band0Box0530 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka350Band0Box0530_40 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_41_valid : leaf_relativeHlawka350Band0Box0530_41.Valid model_relativeHlawka350Band0Box0530 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka350Band0Box0530_41 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_42_valid : leaf_relativeHlawka350Band0Box0530_42.Valid model_relativeHlawka350Band0Box0530 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false) leaf_relativeHlawka350Band0Box0530_42 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_43_valid : leaf_relativeHlawka350Band0Box0530_43.Valid model_relativeHlawka350Band0Box0530 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_relativeHlawka350Band0Box0530_43 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_44_valid : leaf_relativeHlawka350Band0Box0530_44.Valid model_relativeHlawka350Band0Box0530 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka350Band0Box0530_44 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_45_valid : leaf_relativeHlawka350Band0Box0530_45.Valid model_relativeHlawka350Band0Box0530 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka350Band0Box0530_45 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_46_valid : leaf_relativeHlawka350Band0Box0530_46.Valid model_relativeHlawka350Band0Box0530 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true true) leaf_relativeHlawka350Band0Box0530_46 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_47_valid : leaf_relativeHlawka350Band0Box0530_47.Valid model_relativeHlawka350Band0Box0530 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka350Band0Box0530_47 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_48_valid : leaf_relativeHlawka350Band0Box0530_48.Valid model_relativeHlawka350Band0Box0530 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka350Band0Box0530_48 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_49_valid : leaf_relativeHlawka350Band0Box0530_49.Valid model_relativeHlawka350Band0Box0530 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka350Band0Box0530_49 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_50_valid : leaf_relativeHlawka350Band0Box0530_50.Valid model_relativeHlawka350Band0Box0530 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka350Band0Box0530_50 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_51_valid : leaf_relativeHlawka350Band0Box0530_51.Valid model_relativeHlawka350Band0Box0530 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false) leaf_relativeHlawka350Band0Box0530_51 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_52_valid : leaf_relativeHlawka350Band0Box0530_52.Valid model_relativeHlawka350Band0Box0530 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_relativeHlawka350Band0Box0530_52 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_53_valid : leaf_relativeHlawka350Band0Box0530_53.Valid model_relativeHlawka350Band0Box0530 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka350Band0Box0530_53 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_54_valid : leaf_relativeHlawka350Band0Box0530_54.Valid model_relativeHlawka350Band0Box0530 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka350Band0Box0530_54 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_55_valid : leaf_relativeHlawka350Band0Box0530_55.Valid model_relativeHlawka350Band0Box0530 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka350Band0Box0530_55 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_56_valid : leaf_relativeHlawka350Band0Box0530_56.Valid model_relativeHlawka350Band0Box0530 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka350Band0Box0530_56 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_57_valid : leaf_relativeHlawka350Band0Box0530_57.Valid model_relativeHlawka350Band0Box0530 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka350Band0Box0530_57 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_58_valid : leaf_relativeHlawka350Band0Box0530_58.Valid model_relativeHlawka350Band0Box0530 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka350Band0Box0530_58 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_59_valid : leaf_relativeHlawka350Band0Box0530_59.Valid model_relativeHlawka350Band0Box0530 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka350Band0Box0530_59 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_60_valid : leaf_relativeHlawka350Band0Box0530_60.Valid model_relativeHlawka350Band0Box0530 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka350Band0Box0530_60 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_61_valid : leaf_relativeHlawka350Band0Box0530_61.Valid model_relativeHlawka350Band0Box0530 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka350Band0Box0530_61 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_62_valid : leaf_relativeHlawka350Band0Box0530_62.Valid model_relativeHlawka350Band0Box0530 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka350Band0Box0530_62 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_63_valid : leaf_relativeHlawka350Band0Box0530_63.Valid model_relativeHlawka350Band0Box0530 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka350Band0Box0530_63 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_64_valid : leaf_relativeHlawka350Band0Box0530_64.Valid model_relativeHlawka350Band0Box0530 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka350Band0Box0530_64 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0530_65_valid : leaf_relativeHlawka350Band0Box0530_65.Valid model_relativeHlawka350Band0Box0530 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0530) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka350Band0Box0530_65 (by decide +kernel)

private theorem valid_relativeHlawka350Band0Box0530 : tree_relativeHlawka350Band0Box0530.Valid model_relativeHlawka350Band0Box0530 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka350Band0Box0530_0_valid,leaf_relativeHlawka350Band0Box0530_1_valid⟩,⟨leaf_relativeHlawka350Band0Box0530_2_valid,leaf_relativeHlawka350Band0Box0530_3_valid⟩⟩,⟨⟨leaf_relativeHlawka350Band0Box0530_4_valid,leaf_relativeHlawka350Band0Box0530_5_valid⟩,⟨leaf_relativeHlawka350Band0Box0530_6_valid,leaf_relativeHlawka350Band0Box0530_7_valid⟩⟩⟩,leaf_relativeHlawka350Band0Box0530_8_valid⟩,leaf_relativeHlawka350Band0Box0530_9_valid⟩,⟨⟨⟨⟨⟨⟨leaf_relativeHlawka350Band0Box0530_10_valid,⟨leaf_relativeHlawka350Band0Box0530_11_valid,leaf_relativeHlawka350Band0Box0530_12_valid⟩⟩,leaf_relativeHlawka350Band0Box0530_13_valid⟩,⟨⟨leaf_relativeHlawka350Band0Box0530_14_valid,⟨⟨⟨leaf_relativeHlawka350Band0Box0530_15_valid,⟨⟨leaf_relativeHlawka350Band0Box0530_16_valid,leaf_relativeHlawka350Band0Box0530_17_valid⟩,⟨⟨leaf_relativeHlawka350Band0Box0530_18_valid,⟨⟨⟨leaf_relativeHlawka350Band0Box0530_19_valid,leaf_relativeHlawka350Band0Box0530_20_valid⟩,leaf_relativeHlawka350Band0Box0530_21_valid⟩,leaf_relativeHlawka350Band0Box0530_22_valid⟩⟩,leaf_relativeHlawka350Band0Box0530_23_valid⟩⟩⟩,leaf_relativeHlawka350Band0Box0530_24_valid⟩,leaf_relativeHlawka350Band0Box0530_25_valid⟩⟩,⟨leaf_relativeHlawka350Band0Box0530_26_valid,⟨⟨⟨⟨⟨leaf_relativeHlawka350Band0Box0530_27_valid,leaf_relativeHlawka350Band0Box0530_28_valid⟩,⟨⟨leaf_relativeHlawka350Band0Box0530_29_valid,⟨⟨leaf_relativeHlawka350Band0Box0530_30_valid,leaf_relativeHlawka350Band0Box0530_31_valid⟩,leaf_relativeHlawka350Band0Box0530_32_valid⟩⟩,leaf_relativeHlawka350Band0Box0530_33_valid⟩⟩,leaf_relativeHlawka350Band0Box0530_34_valid⟩,leaf_relativeHlawka350Band0Box0530_35_valid⟩,leaf_relativeHlawka350Band0Box0530_36_valid⟩⟩⟩⟩,⟨⟨leaf_relativeHlawka350Band0Box0530_37_valid,⟨leaf_relativeHlawka350Band0Box0530_38_valid,leaf_relativeHlawka350Band0Box0530_39_valid⟩⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka350Band0Box0530_40_valid,⟨leaf_relativeHlawka350Band0Box0530_41_valid,⟨⟨⟨⟨leaf_relativeHlawka350Band0Box0530_42_valid,leaf_relativeHlawka350Band0Box0530_43_valid⟩,leaf_relativeHlawka350Band0Box0530_44_valid⟩,leaf_relativeHlawka350Band0Box0530_45_valid⟩,leaf_relativeHlawka350Band0Box0530_46_valid⟩⟩⟩,leaf_relativeHlawka350Band0Box0530_47_valid⟩,leaf_relativeHlawka350Band0Box0530_48_valid⟩,leaf_relativeHlawka350Band0Box0530_49_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka350Band0Box0530_50_valid,⟨⟨⟨⟨leaf_relativeHlawka350Band0Box0530_51_valid,leaf_relativeHlawka350Band0Box0530_52_valid⟩,leaf_relativeHlawka350Band0Box0530_53_valid⟩,leaf_relativeHlawka350Band0Box0530_54_valid⟩,leaf_relativeHlawka350Band0Box0530_55_valid⟩⟩,leaf_relativeHlawka350Band0Box0530_56_valid⟩,leaf_relativeHlawka350Band0Box0530_57_valid⟩,leaf_relativeHlawka350Band0Box0530_58_valid⟩,leaf_relativeHlawka350Band0Box0530_59_valid⟩⟩⟩⟩,leaf_relativeHlawka350Band0Box0530_60_valid⟩,⟨⟨⟨leaf_relativeHlawka350Band0Box0530_61_valid,leaf_relativeHlawka350Band0Box0530_62_valid⟩,⟨leaf_relativeHlawka350Band0Box0530_63_valid,leaf_relativeHlawka350Band0Box0530_64_valid⟩⟩,leaf_relativeHlawka350Band0Box0530_65_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka350Band0Box0530 (p : ℝ) (hpa : (141/40 : ℝ)≤p) (hpb : p≤(283/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (42190583/32900000 : ℝ) (17065047/8225000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka350Band0Box0530.orders model_relativeHlawka350Band0Box0530.signs := by
    simpa only [model_relativeHlawka350Band0Box0530,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka350Band0Box0530.orders model_relativeHlawka350Band0Box0530.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka350Band0Box0530.orders model_relativeHlawka350Band0Box0530.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka350Band0Box0530.caps j).Valid (141/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka350Band0Box0530_0_valid
    · exact cap_relativeHlawka350Band0Box0530_1_valid
    · exact cap_relativeHlawka350Band0Box0530_2_valid
    · exact cap_relativeHlawka350Band0Box0530_3_valid
    · exact cap_relativeHlawka350Band0Box0530_4_valid
    · exact cap_relativeHlawka350Band0Box0530_5_valid
    · exact cap_relativeHlawka350Band0Box0530_6_valid
    · exact cap_relativeHlawka350Band0Box0530_7_valid
    · exact cap_relativeHlawka350Band0Box0530_8_valid
    · exact cap_relativeHlawka350Band0Box0530_9_valid
    · exact cap_relativeHlawka350Band0Box0530_10_valid
    · exact cap_relativeHlawka350Band0Box0530_11_valid
    · exact cap_relativeHlawka350Band0Box0530_12_valid
    · exact cap_relativeHlawka350Band0Box0530_13_valid
    · exact cap_relativeHlawka350Band0Box0530_14_valid
    · exact cap_relativeHlawka350Band0Box0530_15_valid
    · exact cap_relativeHlawka350Band0Box0530_16_valid
    · exact cap_relativeHlawka350Band0Box0530_17_valid
    · exact cap_relativeHlawka350Band0Box0530_18_valid
    · exact cap_relativeHlawka350Band0Box0530_19_valid
    · exact cap_relativeHlawka350Band0Box0530_20_valid
    · exact cap_relativeHlawka350Band0Box0530_21_valid
    · exact cap_relativeHlawka350Band0Box0530_22_valid
    · exact cap_relativeHlawka350Band0Box0530_23_valid
    · exact cap_relativeHlawka350Band0Box0530_24_valid
    · exact cap_relativeHlawka350Band0Box0530_25_valid
    · exact cap_relativeHlawka350Band0Box0530_26_valid
    · exact cap_relativeHlawka350Band0Box0530_27_valid
    · exact cap_relativeHlawka350Band0Box0530_28_valid
    · exact cap_relativeHlawka350Band0Box0530_29_valid
    · exact cap_relativeHlawka350Band0Box0530_30_valid
  have hExtra : model_relativeHlawka350Band0Box0530.extra.eval (chartPoint p X)≤model_relativeHlawka350Band0Box0530.extra.bound := by
    simp only [model_relativeHlawka350Band0Box0530,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka350Band0Box0530.signs i (model_relativeHlawka350Band0Box0530.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka350Band0Box0530 p (141/40 : ℝ) (283/80:ℚ) (283/203:ℚ) supportGridRelative283d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative283d80n64,support_relativeHlawka350Band0Box0530,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka350Band0Box0530 valid_relativeHlawka350Band0Box0530
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (141/40 : ℝ)≤p) (hb : p≤(283/80 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (42190583/32900000 : ℝ) (17065047/8225000 : ℝ) (730599/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka350Band0Box0530 p ha hb X h he ht

#print axioms solution
