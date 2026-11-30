-- Prove2me | solution 1 for Hlawka350.b0r49
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:07:03.115692+00:00
-- url     : https://prove2.me/submissions/1f7e24dc-1701-43ac-ab8f-1f88624a69f2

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

def gridExponentsRelative113d32n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10218649061348, 10218649061351), (10438631132896, 10438631132899), (10659933959042, 10659933959045),
  (10882545578662, 10882545578665), (11106454313794, 11106454313797), (11331648758913, 11331648758916), (11558117770768, 11558117770771),
  (11785850458726, 11785850458729), (12014836175608, 12014836175611), (12245064508977, 12245064508980), (12476525272849, 12476525272852),
  (12709208499810, 12709208499813), (12943104433501, 12943104433504), (13178203521459, 13178203521462), (13414496408291, 13414496408294),
  (13651973929157, 13651973929160), (13890627103548, 13890627103551), (14130447129348, 14130447129351), (14371425377147, 14371425377150),
  (14613553384811, 14613553384814), (14856822852278, 14856822852281), (15101225636582, 15101225636585), (15346753747084, 15346753747087),
  (15593399340897, 15593399340900), (15841154718503, 15841154718506), (16090012319550, 16090012319553), (16339964718809, 16339964718812),
  (16591004622305, 16591004622308), (16843124863583, 16843124863586), (17096318400138, 17096318400141), (17350578309965, 17350578309968),
  (17605897788250, 17605897788253), (17862270144186, 17862270144189), (18119688797901, 18119688797904), (18378147277504, 18378147277507),
  (18637639216240, 18637639216243), (18898158349743, 18898158349746), (19159698513393, 19159698513396), (19422253639758, 19422253639761),
  (19685817756137, 19685817756140), (19950384982180, 19950384982183), (20215949527593, 20215949527596), (20482505689919, 20482505689922),
  (20750047852397, 20750047852400), (21018570481891, 21018570481894), (21288068126888, 21288068126891), (21558535415560, 21558535415563),
  (21829967053894, 21829967053897), (22102357823872, 22102357823875), (22375702581725, 22375702581728), (22649996256225, 22649996256228),
  (22925233847045, 22925233847048), (23201410423160, 23201410423163), (23478521121305, 23478521121308), (23756561144473, 23756561144476),
  (24035525760462, 24035525760465), (24315410300471, 24315410300474), (24596210157727, 24596210157730), (24877920786161, 24877920786164),
  (25160537699120, 25160537699123), (25444056468117, 25444056468120), (25728472721615, 25728472721618), (26013782143851, 26013782143854),
  (26299980473688, 26299980473691)
]

def supportGridRelative113d32n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative113d32n64[i.val]!⟩

theorem supportGridValidRelative113d32n64 : supportGridRelative113d32n64.Valid (113/81:ℚ) (113/81:ℚ) := by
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
private def cap_relativeHlawka350Band0Box0490_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1000000000079/1000000000000:ℚ),(3231/12500000:ℚ),(148743/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_0_valid : cap_relativeHlawka350Band0Box0490_0.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_0) (p:=(141/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(113895629/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113895629/2000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000157/2000000000000:ℚ),(148743/100000000:ℚ),(148743/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_1_valid : cap_relativeHlawka350Band0Box0490_1.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_1) (p:=(141/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(999846381329/1000000000000:ℚ),(135819/50000000:ℚ),(148737/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_2_valid : cap_relativeHlawka350Band0Box0490_2.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_2) (p:=(141/40:ℚ)) (caps:=![⟨(113895629/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113895629/2000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9998463813739/10000000000000:ℚ),(135819/50000000:ℚ),(25847/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_3_valid : cap_relativeHlawka350Band0Box0490_3.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_3) (p:=(141/40:ℚ)) (caps:=![⟨(113895629/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113895629/2000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(113895629/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996927757489/10000000000000:ℚ),(271627/100000000:ℚ),(271627/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_4_valid : cap_relativeHlawka350Band0Box0490_4.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_4) (p:=(141/40:ℚ)) (caps:=![⟨(113895629/2000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(113895629/2000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_5 : RectangleCap := ⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4998799754269/5000000000000:ℚ),(164147/100000000:ℚ),(271627/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_5_valid : cap_relativeHlawka350Band0Box0490_5.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_5) (p:=(141/40:ℚ)) (caps:=![⟨(113895629/2000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(113895629/2000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(2377928267/10000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(2377928267/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_6 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1249448059661/1250000000000:ℚ),(379107/100000000:ℚ),(33949/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_6_valid : cap_relativeHlawka350Band0Box0490_6.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_6) (p:=(141/40:ℚ)) (caps:=![⟨(2377928267/10000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(2377928267/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_7 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(4998799754269/5000000000000:ℚ),(271627/100000000:ℚ),(164147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_7_valid : cap_relativeHlawka350Band0Box0490_7.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_7) (p:=(141/40:ℚ)) (caps:=![⟨(113895629/2000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(113895629/2000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_8 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(999846381329/1000000000000:ℚ),(135819/50000000:ℚ),(4491/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_8_valid : cap_relativeHlawka350Band0Box0490_8.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_8) (p:=(141/40:ℚ)) (caps:=![⟨(113895629/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113895629/2000000000000:ℚ),(6183813/1250000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(6183813/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_9 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(2499064035009/2500000000000:ℚ),(379107/100000000:ℚ),(82063/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_9_valid : cap_relativeHlawka350Band0Box0490_9.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_9) (p:=(141/40:ℚ)) (caps:=![⟨(2377928267/10000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(2377928267/10000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_10 : RectangleCap := ⟨⟨(1/16:ℚ),(3/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(2499750530039/2500000000000:ℚ),(164153/100000000:ℚ),(47203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_10_valid : cap_relativeHlawka350Band0Box0490_10.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_10) (p:=(141/40:ℚ)) (caps:=![⟨(113895629/2000000000000:ℚ),(6183813/1250000000000:ℚ)⟩,⟨(113895629/2000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(2377928267/10000000000000:ℚ),(6183813/1250000000000:ℚ)⟩,⟨(2377928267/10000000000000:ℚ),(113895629/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_11 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(2499246703697/2500000000000:ℚ),(379121/100000000:ℚ),(47197/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_11_valid : cap_relativeHlawka350Band0Box0490_11.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_11) (p:=(141/40:ℚ)) (caps:=![⟨(2377928267/10000000000000:ℚ),(6183813/1250000000000:ℚ)⟩,⟨(2377928267/10000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(6183813/1250000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(113895629/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_12 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(9994241632013/10000000000000:ℚ),(379057/100000000:ℚ),(379057/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_12_valid : cap_relativeHlawka350Band0Box0490_12.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_12) (p:=(141/40:ℚ)) (caps:=![⟨(2377928267/10000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩,⟨(2377928267/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_13 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9998330344989/10000000000000:ℚ),(271637/100000000:ℚ),(47203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_13_valid : cap_relativeHlawka350Band0Box0490_13.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_13) (p:=(141/40:ℚ)) (caps:=![⟨(113895629/2000000000000:ℚ),(6183813/1250000000000:ℚ)⟩,⟨(113895629/2000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(6183813/1250000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(113895629/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_14 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(1249448059661/1250000000000:ℚ),(33949/12500000:ℚ),(379107/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_14_valid : cap_relativeHlawka350Band0Box0490_14.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_14) (p:=(141/40:ℚ)) (caps:=![⟨(113895629/2000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩,⟨(113895629/2000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_15 : RectangleCap := ⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(4999135629269/5000000000000:ℚ),(164147/100000000:ℚ),(164147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_15_valid : cap_relativeHlawka350Band0Box0490_15.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_15) (p:=(141/40:ℚ)) (caps:=![⟨(113895629/2000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(113895629/2000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩,⟨(2377928267/10000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(2377928267/10000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_16 : RectangleCap := ⟨⟨(1/16:ℚ),(3/32:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(2499064035009/2500000000000:ℚ),(82063/50000000:ℚ),(379107/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_16_valid : cap_relativeHlawka350Band0Box0490_16.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_16) (p:=(141/40:ℚ)) (caps:=![⟨(113895629/2000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩,⟨(113895629/2000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(2377928267/10000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩,⟨(2377928267/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_17 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(5/64:ℚ)⟩,⟨(2499127328703/2500000000000:ℚ),(379107/100000000:ℚ),(61809/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_17_valid : cap_relativeHlawka350Band0Box0490_17.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_17) (p:=(141/40:ℚ)) (caps:=![⟨(2377928267/10000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(2377928267/10000000000000:ℚ),(1250503343/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(113895629/2000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(1250503343/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_18 : RectangleCap := ⟨⟨(3/32:ℚ),(7/64:ℚ),(5/64:ℚ),(3/32:ℚ)⟩,⟨(9996509855661/10000000000000:ℚ),(19471/6250000:ℚ),(102317/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_18_valid : cap_relativeHlawka350Band0Box0490_18.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_18) (p:=(141/40:ℚ)) (caps:=![⟨(2377928267/10000000000000:ℚ),(1250503343/10000000000000:ℚ)⟩,⟨(2377928267/10000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩,⟨(4094361481/10000000000000:ℚ),(1250503343/10000000000000:ℚ)⟩,⟨(4094361481/10000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_19 : RectangleCap := ⟨⟨(7/64:ℚ),(1/8:ℚ),(5/64:ℚ),(3/32:ℚ)⟩,⟨(19990064701667/20000000000000:ℚ),(5583/1250000:ℚ),(204609/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_19_valid : cap_relativeHlawka350Band0Box0490_19.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_19) (p:=(141/40:ℚ)) (caps:=![⟨(4094361481/10000000000000:ℚ),(1250503343/10000000000000:ℚ)⟩,⟨(4094361481/10000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(1250503343/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_20 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(5/64:ℚ),(3/32:ℚ)⟩,⟨(9995876555661/10000000000000:ℚ),(23693/6250000:ℚ),(102317/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_20_valid : cap_relativeHlawka350Band0Box0490_20.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_20) (p:=(141/40:ℚ)) (caps:=![⟨(2377928267/10000000000000:ℚ),(1250503343/10000000000000:ℚ)⟩,⟨(2377928267/10000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(1250503343/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(2377928267/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_21 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(499118401463/500000000000:ℚ),(148673/100000000:ℚ),(1559301/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_21_valid : cap_relativeHlawka350Band0Box0490_21.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_21) (p:=(141/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(37731887849/5000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(37731887849/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_22 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(499118401463/500000000000:ℚ),(1559301/100000000:ℚ),(148673/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_22_valid : cap_relativeHlawka350Band0Box0490_22.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_22) (p:=(141/40:ℚ)) (caps:=![⟨(6555529799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_23 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000157/2000000000000:ℚ),(427011/50000000:ℚ),(148743/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_23_valid : cap_relativeHlawka350Band0Box0490_23.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_23) (p:=(141/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_24 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000000157/2000000000000:ℚ),(148743/100000000:ℚ),(427011/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_24_valid : cap_relativeHlawka350Band0Box0490_24.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_24) (p:=(141/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(37731887849/5000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(37731887849/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_25 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996473605157/2000000000000:ℚ),(853623/100000000:ℚ),(1559301/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_25_valid : cap_relativeHlawka350Band0Box0490_25.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_25) (p:=(141/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(37731887849/5000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(6555529799/10000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(37731887849/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_26 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1996473605157/2000000000000:ℚ),(1559301/100000000:ℚ),(853623/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_26_valid : cap_relativeHlawka350Band0Box0490_26.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_26) (p:=(141/40:ℚ)) (caps:=![⟨(6555529799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6555529799/10000000000000:ℚ),(37731887849/5000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(37731887849/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band0Box0490_27 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000000071/2500000000000:ℚ),(427011/50000000:ℚ),(427011/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band0Box0490_27_valid : cap_relativeHlawka350Band0Box0490_27.Valid (141/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band0Box0490_27) (p:=(141/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(37731887849/5000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37731887849/5000000000000:ℚ),(37731887849/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka350Band0Box0490 : ChartReplay 64 267 28 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative113d32n64 (by decide) (113/81:ℚ) 972419818231124942778148033307495348369023598406466436704125292881499427166114905020841536822192874301590450791047119381544671907401383069963098774760308535823375241380539525099781300460327641561858230596790147352262921188712582920635549486600082423141718566805400886204525136233814027742723230566479276976552853235042289598135117463485591742274662859277235684951764812360922904285918098153901087057155410771638833854931450154414954434226636475351781284922217135073745822057207648926235681693633895852100671243744567757038279546762896789430763366516988778571908365865386662508439258857472278271145394671370851522346551065998027151012447531267389371705141637622447314919629349128373366596407364094631810548350207380584501054041255682003111062378845490616829286697702987143007581172322679849156027261529803991677912014364229401966414733522637750185130999660157694443272739814245639734375796950050513575566900295392226676067458379820026316739903412479349486976616072887014757570320903111553867918655560857329698250757645831015387924930523709553501952352329144494862455158557357164247435448193171556105242166188075184500507136809609331923851663374421102433921634005464820429645527929705121315245567694579149876663941054224744455063147624510741766634257685091121471325809317878902010490471500760308542844081607576535585675024118267814615700195538145929680543319507421479537021341539344510057163383439454795556640855655921066398370746230231133630688094279891561174816415768303514654270567934289581580073433345516982580576849440884398722439628108935727233358178882764720773356551948913089996653549587871622216246195483120674893789293434342041980982602633233415891573490304115823803420156098288582386014849193258947073012524967981087025491317907777661146845942256554910656853956376199447952093144746764337916079645882914276134712745826413849625664871160915681796053218699531814596386215366463698490060772847632307301923293173753125297863451268755194770607093618523458631581025221747557655125503556201454416191274174315163877128550114673645980691752364676804486587192597383930799403694309269023880742407371589069964582313929790205198301301423852849084983987178070259817123207488957327904630932641969353089595199735039320612005694309576054053684151887239353998277777221817256505918357731130776077753454378901952845342593276986996033353563752898976434194904899006730205305493435541234856361698789675940579960359758264958121172596318579545445100374399565595311229020532564490484935921680265099464608711263011632288367184299005983334042451528232567385534279521662945713455883297769532492878987100950472331491444080079044494946855295230197723436367166340113949976761654273325567734571093974231742020759870277155963970076301655111192357020374572600288228611810984170995713843217095309753723042439377570521159478054606158943826264466427974720966978766656716521693989355153038731144914525862560017911785559623334739873406413873682655213495616441806025856467706382541677699434061896660262466200951195904109287678477364823524727535236737456203163545279067797143524883354081580976233738193478539956546021734508097527278198723445895136858741375903865513089050442134209777195508210473680424136665766516773630391103283422726966843251850958164851103125984432272430301220429020230208410002171872313015461620147007003562722080843972371711647843942245205068200774613712069409747183566063983885139598878581892918061917155867462474337212376834299305328150276441682900176885978638482899158554444708050718577829822328685697864149158691424862472709108302441430983121543929142734796254002508808418946303901385304225167958775954041685649644325535527447203667107647472716467888223655067643539294880553928004635641197691062525446667980754038726764918009841609175566600324354082531724837559866029212999605480010577159182770527804621161480785164653928925107867134234633470133084334722683568363034842262436449303253701387084027988827549387937491181546430916708143898671236406658635017273986753306472251030354245051411012086513371234881919237879179728679704929735584481781973384458399039454067269693064830965885602938343748637404776568674068380235701158404443975204658050132315064968368390029125460142044267010444028718040450899628120063680771528608141388849881629636496542990228378821477561668288983968174763734687865792084178817090615263856938175312346442743737433568342935421426496975655349737623818574584861180084967772582749775346018933203563218145065239687934992091256722573360652172743092570920179794955142590117019825304393648132635095148771423210151123026221021441615832770139016576999972287948839286779457413982709402703192330464478203932622223610377522229122582912880966163247982007270829350448062503284830255274374932090135552139241505257680606527033195002871421628262091503484968041037729517161515228630314112150345048613533013372325921804180666968787896639585815639263901679596969625453034951529082410006669034458210382924239353809345188457466268486751679430751553986322112758617184792235730511470351929177070713953869576271641229438638179677394773517386867091166562808128509216511583482455396811267473831902321841937959881156557791761485181402259814371571769100233899478282749456279949887894220672832279033457399792778022313983884623981342880450990234154022162200070981833983045414249145689602259350778344030744972631460337094843393115816786980518387478219423825230552383662775948937136599961233041975518999860156941582645220731498528684622609133753481639935719136653087470422166677110690033399613282175396351530004272676788999325226226716370915818935329318696233390718239052197907886192999457679238296319131978887884145130139430116134327698378593754100616344176101894164775040136916145450801818465360465871528951162017835590353713682396146357091085342420355135071403669530019897541656326062501541123594115149509230045256686420937691401480530099204425376649196520209750560881975665773192025563272037964834267185626085018756851261326550831162069001040638864338650019970483144728399924759082788276820418259302547884199985421974669246060194652664555310209469553047535739009178232242461056562341008023758367926723770128575365740994138792695458655906518986215326206923799895212420755856601475809616873975677985935126842802407915749991856828855179138148653366920748960926385388409694540619824522607913263453552521851332745028035710819680152534047713067312385272340303303667022276471023206256520080807513345513749089367558901250016615999215118247262399080548866548489709349733768498332639271627594711548665020107090780641051682260669343784194618679974132542618034631951015818137899107706037882369861052672604435469257868967594216214351607392679135953764940435709881317560464305602568018184848831025757309327668313229309047797658673590842984611542541136709342313924349007804331296763587314879172724458713515012819624960588852834402951462491257492187974997441034346887317253113499316027677136615754917176251295040012855463831976905588072358241799 j.val
  caps := ![cap_relativeHlawka350Band0Box0490_0,cap_relativeHlawka350Band0Box0490_1,cap_relativeHlawka350Band0Box0490_2,cap_relativeHlawka350Band0Box0490_3,cap_relativeHlawka350Band0Box0490_4,cap_relativeHlawka350Band0Box0490_5,cap_relativeHlawka350Band0Box0490_6,cap_relativeHlawka350Band0Box0490_7,cap_relativeHlawka350Band0Box0490_8,cap_relativeHlawka350Band0Box0490_9,cap_relativeHlawka350Band0Box0490_10,cap_relativeHlawka350Band0Box0490_11,cap_relativeHlawka350Band0Box0490_12,cap_relativeHlawka350Band0Box0490_13,cap_relativeHlawka350Band0Box0490_14,cap_relativeHlawka350Band0Box0490_15,cap_relativeHlawka350Band0Box0490_16,cap_relativeHlawka350Band0Box0490_17,cap_relativeHlawka350Band0Box0490_18,cap_relativeHlawka350Band0Box0490_19,cap_relativeHlawka350Band0Box0490_20,cap_relativeHlawka350Band0Box0490_21,cap_relativeHlawka350Band0Box0490_22,cap_relativeHlawka350Band0Box0490_23,cap_relativeHlawka350Band0Box0490_24,cap_relativeHlawka350Band0Box0490_25,cap_relativeHlawka350Band0Box0490_26,cap_relativeHlawka350Band0Box0490_27]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka350Band0Box0490_0 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4074949114766840202393323093929249168560921876087386935236390851022090666018963136454636943006336727434207272094089427819552541130065321274013200839330056098548893069646784247019427301377560904617406780058234322437014364370829958383463373405589633 (-38603154622623691406029/8225000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_1 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4074671454478346557892979639185239304357091006040312077088644990448213642024723240370913567604728121987941898264327257283084124794025745586915941572551126102607815593627555880147652016282283112059003123003719609094726082373851909150848058188128514 (-15440209619190072121213/3290000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_2 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4074836878539530627152265752184892138129391619274075556970141168603333256529729158593467309258303876664886363198729769008628234673439010766174457694757707331746730290124474506120239619787194492301618876629729953096564041335925693470167204805763330 (-30881673423906521649/6580000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_3 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4074730138214741840348612724776654386649603721418185763838165860658553194432689966528099536693428126988404904987377194656763989100742673691548350735790463292000448392117825563990005315041562454570587267895944089150931161169960626685062437175058690 (-38601080175635689965221/8225000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_4 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075605888141548040987123642206646702445000076156225002193818587886997693413689131991519953093594577917446971562777863998055602274409956037006769280305861536350661014995494762433518888205912604278360014685605695234626490673114469737080258779111555 (-193046879757798392159709/41125000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_5 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075721849080044493075744273804744057433799002512293916236925825007295998356691570982761766891706936888213079459326456697078938196095366943203615295126231263898522410459644786997927976197237903289626438878242160300970709851459650245471646864896129 (-386104750006519921134249/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_6 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4073523774587949667233881071817124319054705283517803190013615645585111408140117354389602934316453025629893134283365079402293632981335292876089551464241447295370873459787597232539611968632681429853792951732274599789023437544629002421422128705093761 (-192948257939428842879239/41125000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_7 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075665092816570999834315206264341889525856609315257535243980638733607351930731629763369632332729168349409924790861575056330214371373485781165505478225469091899069142971715083718029777094409171960710186419096026775425841592490635350838463408660745 (-193049685727978415944637/41125000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_8 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075761388321877074580338670961003859556847935999399213067899509380674542531667988368875888739451828850535846030650700409812939014615946394186226243264872877280969546154075668855859722396447243796122652276104987888159806305972154895126028293792009 (-193054246045473135813813/41125000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_9 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075673089224503839270423140967608729672092607296289132809050298083536362896501536610143353453742605895892944370164274936729652731236848328748820377376022591871345687925570568317416026451221307022373451949215179735834591290612189858804345138012290 (-386100132711450860518377/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_10 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4074132829984371657636845992888097817743745661496424110648770743793945273219917963193751573904418234051145584747952711381987421227758835447264380149850048868625847795535968299346426812489414891478780431556798105308813335603774930318865665048469766 (-12061069128999903215291/2570312500000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_11 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075637248646927640691932640799951239918773794395654728921985726051430098571611651140845952475507927496517197472753064373873440141084908476383272577532144286473487616313968021428331056979741314366283652968411096729311471738318271746078952945377545 (-48262091342487296239289/10281250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_12 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075754928682895014218470305546441689876933447496713376782227422859232434085589748367799875323297741131656277212252737883449871583108970588956091206719591473412116548719297095119803467706283648441142035972822809169271939722181476389045481482772745 (-96526971635615972621209/20562500000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_13 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075673610163131381111600347781322261739908254686525770724999796820815748597199567766969941468006362743885551993416958877318453736803795866199097055370799698838511927342643486080651200122710908358074947612137695190702368888009109506902361501282434 (-386100174507329741699851/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_14 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075730991552958974789365192947329498262955831861871094867387628887081502111209855431509510226227136379247334569845155193434667125525444661922592829577026748984304530981330596909522615337579061410840971323458125731172894026348867341315900799922305 (-193052806953570581360281/41125000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_15 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075751516534884972813369160068173186740586131415974337859794832353787308468771487402777370577280445286018717099546397346676755618844987861907633351806443596912468309653618723616453217451357969294972989416068800799700681842673139685517950371139713 (-193053780285310445532137/41125000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_16 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075688456914017774048790610625429673050820928812029051175504518841392559610044529209925859003591396015436496166173801271832696022237592589510117537369085110163724802994639470536772530212552305200632279488952433305117886611613427055257674779975809 (-193050792950081268495063/41125000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_17 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075132250741362232024342061398864329134316136606100901933059235344602713049191536712751192650694799745787405536655990300295440962803109432425381273683072748419618243859066140542891214438869476799999585215704944004274029814993564374561086014206081 (-386048895697327892676439/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_18 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075719166246112809071622618761699559843654065496560380050272408548764726554819053426543491766524165061063516412992509562586939728932284668645247394656620880789519991085238327904129735251580346372747124507062253185666636519989124425360924677792009 (-193052251855619023682137/41125000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_19 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075625449387013221709914411010473099255027076384802501700519646018372359301466269146751561853181742937033386929687488780069403799244154960172929960730306979097120107886770203160496912926667327851063422134395542104782902013949817299611372458369289 (-96523903830899696846209/20562500000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_20 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075708955849012634001611901459145511195747389474518014076951431722152365494477714710457190153990143196476573045704290779762634608940360560634508487817543863621815477770176939595764700460173903035859345818599850315445296637200572641917066017017987 (-96525881975229227591291/20562500000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_21 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075760606913935471769175471640930508130569647661418222831082360985527197554662993670438048959393603330316672328294770101006288296926975301856519224753653248330048781320775981714476493686010994658000341852099419884430506287918478363324829339246866 (-7722168311038556210817/1645000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_22 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075719713231671456718809243050669863793637331055453159264944364586409830629137776066511624855517834234478167618656566687299955434537052396173576843450206840189364980237862645633999866122947244248837206630615689469471799345406884017124480698159232 (-772209100574449395166341/164500000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_23 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075638941697467414154048151587797185331984945043214234774138273054622339422075148078302614688231835521269229761067752469175139535254625663709976898586447812477174481053769247682757195461236462912534252154302146539162721179819961996452136118935828 (-386096893169442061680789/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_24 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075720729061995169948801324588913043413560642633152144055856743829293681553072730659712371958377289818670498445137338652721377859021910473765593110203077538700201498636353139668649433861861699427340774925435606237811913912759451543932609764548873 (-96526160402415389002459/20562500000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_25 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075739717274969985737302563995433413033289515497087781293627249262863197023809935595180598549963375148471164701788690756686985757379605666726629592216344185375890614933888881271261624742215186098655343266697967911106179408398079577890239708868738 (-386106439410225202923039/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_26 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075718462978965890976966245211484823983512008771350556596487024667495556457555307601371180702016599541509926603861962414159846985754707221104645922632238269606383427498117982841347183343002703771548669016021037612535305729879890516648977552121986 (-96526107884324319866291/20562500000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_27 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075627350813004113234762105336280258591110265251801774157205560565409056641874957995624558154861611601749304930298314183213832257547408967419123492861355815838816100006913079252109078529080345823931558712127930826475972000043668365735167440355458 (-96523949067593513189959/20562500000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_28 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075694135145057892904595630980210728690487389875160279139061785409644260601157998968041109907556711203757699526266257247831584000417376266590204348328497798215746535099382226011676019160468196646846217179105412717567190262564889031623255044153609 (-193051059999941885944637/41125000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_29 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075720624874270190017411694724889311668216451094433428408515910048374348605702499320124859776539255837913823760283845306431121601932500961005985293658982685091363420150956910192300258194928792450555189516645321181339724748621867352621788817285385 (-96526159332923049658709/20562500000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_30 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075720729061995065546137806643962465435518155362146236846705322147848779253127822046545085143479625609126146687228966634396972297633565063110291907483292699301427398997354628720631237050511707362182073360601172969369564711339763740546469133836553 (-77220928039877432221767/16450000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_31 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075738909820097505881487864030705889350721777140113959995435979991269493131220339081136055306190023610443687164826998917140718837419602278751597932238920677546036876286182629510081315745164749531293685502862701612072334795730951895503145169088642 (-386106362944543230820413/82250000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_32 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075257432293567208773871466220701571577882519886804236358739098690930044284917603597566183972143523818692017783276869519377741075178167790445609323830291045632694766730959796184999158335105615964670376815303416749433229473373346197043317467799814 (-7721215140832721757/1645000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_33 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4072586111105257159555967220519166366248690623550086070319539147578526904057605138655111958775822577589803460686659953800702102272943871328763093621770268921915114355236681148511798844173765973644775008685460544709812873805225817267737218847367425 (-77161538054698376556507/16450000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_34 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075655403358098338512982689472312856747952226289927298450414549393828161792654775127411276299803210619736182318771900587138571335128927189577939971237998746635445551505815290710523181689791768538873824538646429412751107197662045757666644724834561 (-77219691203951593763493/16450000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_35 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4072663574679176566203657335901316383892481030154638695413180261336279228926229159020767825460556463133112616908734509662396158011993777639184880819271467432169781775530743391567560462571363720276101201942750561852339918754189780746467429328118017 (-9645375807603780602637/2056250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_36 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4073604832638399219748284983802342851168103250900408778245176352366085818522570508086884648379996165779940143685971740685706884033940764902993862735126895637653346143932367510499516212137201409376071344026747958463170487616113742364295999172550784 (-77180840757827726588493/16450000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_37 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4074108580291258521043439868141583280914038252965111477497143080106551143674204042839258899887389127448943533262515551696205959597644320334401323032239623119888383110074005874756633126333937332589391965429252825989697083503270930351378677434241152 (-9648798102785290924173/2056250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_38 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075714347563808023780082153770247070414266953416766954003030270956601089407084613445006868193199591557409183682457215959256269667696215138000639837405404672418023659255283306176463224884891097073239010201497185271352736855902629515395988607918208 (-38610403387607607585221/8225000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_39 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075412072925160805494868994772951918563904041898124516479861268888968366130318919453667856082151045542703159432196278271203950253005108357612209548551644758776691748492510549543861743839283378012163078365891642198853314131024344969992291120464000 (-77215081116601278040959/16450000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_40 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4074012362926746468258317071797413697156225655277440967275499700552689709403698306141457981027294642232257250321810982411263053249501019622711995770147041967825259467462861890336601835932671081364505184783020699001626741076502606381444565360992534 (-77188560508287974110959/16450000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_41 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4074674241500004409836931883788766977401921346418951173061422029445715400617778805111548387659831221541266652362343780244239545763353608850025904479883620828045238742707775702826143787806422861054265572016603024839885418719556349843386305411571991 (-1544022028433564289/329000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_42 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075284260632887076353913918543844425188040362107733253315740427256406293116748648360538672094673988433007674258226390240808974263348816390280874715007900550728329716642235750397576570246778211211462517590247455966831811736625411404034597018595458 (-1544253162645163503/329000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_43 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4070887278146893033692631453345752901447969314158680364667541814587918149700213691790200673022191133452517456585094601424978031712857963256685024712372042632162584569694299909494190115184644386568585878269179922347125063284584479101210943897178242 (-19282337832572411330137/4112500000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_44 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075725235181123960049555980725621519427362981635557230780590569158164091416676219167401519028580948813011625934845990423862871651198859713612922401681023609869136374287527367941650903047675930978104132478917184883204996181957039620862153395818626 (-772210138218090891/164500000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_45 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4071590232730934719676520927373291748318233881609587582789327654909267050000044352163879725075373432559340122112690105933911479280021739254624606766473354815603880429452316748574319451827981247873939082545716342020488319530105543973461677312278658 (-38571334793639399906507/8225000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_46 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075651887022361957181108214484651246300195995457998256602256853580850706865039686862830688776919827119309847231430456280988946539554670072780437009796537777175282273366535165718569599929493716681396490441470262508288133781632609616044557228597505 (-77219623332586201849521/16450000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_47 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075703121336383221814575348173319615095439449200440982250134118112493621224549461998738566221660831026451108977497905960720754187940806240035891869804084303320021811837876580130602259992438851519528943580867798283763273504853803025963052918923542 (-38610297302295328966233/8225000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_48 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4060569385360747240348341864975528274374056087273902019610802571722695279840717246515585650330797747898861315764531249386706090317059063108329787886748454272608310249291565215134361842838020234113285015576438614612360417079770070919905262305304855 (-7693386278394551691/1645000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band0Box0490_49 : ReplayLeaf 267 28 := (decodeReplayLeaf 16 4075122613376752267025552374413174259426527689984698676451547108183493128699498400533454068995359928316757391713924075120616773792492198927159556648203507972086684415221689639833783078517137840603443057616259987059587568390325831267137216961568898 (-193023989452924291710777/41125000000000000000000:ℚ) true)

private def tree_relativeHlawka350Band0Box0490 : ChartTree 267 28 :=
  .split 1 false
    (.split 0 true
      (.split 2 true
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka350Band0Box0490_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka350Band0Box0490_1)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka350Band0Box0490_2)
                    (.split 1 true
                      (.leaf leaf_relativeHlawka350Band0Box0490_3)
                      (.split 0 true
                        (.leaf leaf_relativeHlawka350Band0Box0490_4)
                        (.split 2 true
                          (.split 0 false
                            (.leaf leaf_relativeHlawka350Band0Box0490_5)
                            (.split 1 true
                              (.split 2 true
                                (.leaf leaf_relativeHlawka350Band0Box0490_6)
                                (.split 0 true
                                  (.split 2 false
                                    (.leaf leaf_relativeHlawka350Band0Box0490_7)
                                    (.leaf leaf_relativeHlawka350Band0Box0490_8))
                                  (.leaf leaf_relativeHlawka350Band0Box0490_9)))
                              (.split 2 true
                                (.leaf leaf_relativeHlawka350Band0Box0490_10)
                                (.split 0 true
                                  (.split 2 false
                                    (.leaf leaf_relativeHlawka350Band0Box0490_11)
                                    (.leaf leaf_relativeHlawka350Band0Box0490_12))
                                  (.leaf leaf_relativeHlawka350Band0Box0490_13)))))
                          (.split 0 false
                            (.split 2 true
                              (.split 1 false
                                (.split 2 false
                                  (.leaf leaf_relativeHlawka350Band0Box0490_14)
                                  (.leaf leaf_relativeHlawka350Band0Box0490_15))
                                (.leaf leaf_relativeHlawka350Band0Box0490_16))
                              (.leaf leaf_relativeHlawka350Band0Box0490_17))
                            (.split 2 true
                              (.split 1 false
                                (.split 0 true
                                  (.split 2 false
                                    (.split 1 true
                                      (.leaf leaf_relativeHlawka350Band0Box0490_18)
                                      (.leaf leaf_relativeHlawka350Band0Box0490_19))
                                    (.split 1 true
                                      (.split 0 true
                                        (.leaf leaf_relativeHlawka350Band0Box0490_20)
                                        (.split 2 true
                                          (.split 0 false
                                            (.leaf leaf_relativeHlawka350Band0Box0490_21)
                                            (.leaf leaf_relativeHlawka350Band0Box0490_22))
                                          (.leaf leaf_relativeHlawka350Band0Box0490_23)))
                                      (.leaf leaf_relativeHlawka350Band0Box0490_24)))
                                  (.split 2 false
                                    (.leaf leaf_relativeHlawka350Band0Box0490_25)
                                    (.split 1 true
                                      (.leaf leaf_relativeHlawka350Band0Box0490_26)
                                      (.leaf leaf_relativeHlawka350Band0Box0490_27))))
                                (.split 0 true
                                  (.split 2 false
                                    (.leaf leaf_relativeHlawka350Band0Box0490_28)
                                    (.split 1 true
                                      (.leaf leaf_relativeHlawka350Band0Box0490_29)
                                      (.leaf leaf_relativeHlawka350Band0Box0490_30)))
                                  (.leaf leaf_relativeHlawka350Band0Box0490_31)))
                              (.leaf leaf_relativeHlawka350Band0Box0490_32)))))))))
              (.leaf leaf_relativeHlawka350Band0Box0490_33))
            (.split 1 true
              (.leaf leaf_relativeHlawka350Band0Box0490_34)
              (.leaf leaf_relativeHlawka350Band0Box0490_35)))
          (.split 1 true
            (.split 2 false
              (.split 2 false
                (.leaf leaf_relativeHlawka350Band0Box0490_36)
                (.split 1 false
                  (.leaf leaf_relativeHlawka350Band0Box0490_37)
                  (.leaf leaf_relativeHlawka350Band0Box0490_38)))
              (.leaf leaf_relativeHlawka350Band0Box0490_39))
            (.leaf leaf_relativeHlawka350Band0Box0490_40)))
        (.leaf leaf_relativeHlawka350Band0Box0490_41))
      (.split 2 true
        (.split 2 false
          (.split 1 true
            (.leaf leaf_relativeHlawka350Band0Box0490_42)
            (.leaf leaf_relativeHlawka350Band0Box0490_43))
          (.leaf leaf_relativeHlawka350Band0Box0490_44))
        (.leaf leaf_relativeHlawka350Band0Box0490_45)))
    (.split 0 true
      (.split 2 true
        (.split 0 false
          (.leaf leaf_relativeHlawka350Band0Box0490_46)
          (.leaf leaf_relativeHlawka350Band0Box0490_47))
        (.leaf leaf_relativeHlawka350Band0Box0490_48))
      (.leaf leaf_relativeHlawka350Band0Box0490_49))

private theorem support_relativeHlawka350Band0Box0490 : ∀ j, ((model_relativeHlawka350Band0Box0490.support j).witness).Valid supportGridRelative113d32n64 (113/81:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka350Band0Box0490_0_valid : leaf_relativeHlawka350Band0Box0490_0.Valid model_relativeHlawka350Band0Box0490 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka350Band0Box0490_0 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_1_valid : leaf_relativeHlawka350Band0Box0490_1.Valid model_relativeHlawka350Band0Box0490 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka350Band0Box0490_1 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_2_valid : leaf_relativeHlawka350Band0Box0490_2.Valid model_relativeHlawka350Band0Box0490 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka350Band0Box0490_2 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_3_valid : leaf_relativeHlawka350Band0Box0490_3.Valid model_relativeHlawka350Band0Box0490 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_relativeHlawka350Band0Box0490_3 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_4_valid : leaf_relativeHlawka350Band0Box0490_4.Valid model_relativeHlawka350Band0Box0490 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka350Band0Box0490_4 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_5_valid : leaf_relativeHlawka350Band0Box0490_5.Valid model_relativeHlawka350Band0Box0490 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka350Band0Box0490_5 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_6_valid : leaf_relativeHlawka350Band0Box0490_6.Valid model_relativeHlawka350Band0Box0490 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka350Band0Box0490_6 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_7_valid : leaf_relativeHlawka350Band0Box0490_7.Valid model_relativeHlawka350Band0Box0490 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=(((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka350Band0Box0490_7 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_8_valid : leaf_relativeHlawka350Band0Box0490_8.Valid model_relativeHlawka350Band0Box0490 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=(((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka350Band0Box0490_8 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_9_valid : leaf_relativeHlawka350Band0Box0490_9.Valid model_relativeHlawka350Band0Box0490 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka350Band0Box0490_9 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_10_valid : leaf_relativeHlawka350Band0Box0490_10.Valid model_relativeHlawka350Band0Box0490 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka350Band0Box0490_10 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_11_valid : leaf_relativeHlawka350Band0Box0490_11.Valid model_relativeHlawka350Band0Box0490 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=(((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka350Band0Box0490_11 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_12_valid : leaf_relativeHlawka350Band0Box0490_12.Valid model_relativeHlawka350Band0Box0490 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=(((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka350Band0Box0490_12 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_13_valid : leaf_relativeHlawka350Band0Box0490_13.Valid model_relativeHlawka350Band0Box0490 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka350Band0Box0490_13 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_14_valid : leaf_relativeHlawka350Band0Box0490_14.Valid model_relativeHlawka350Band0Box0490 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka350Band0Box0490_14 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_15_valid : leaf_relativeHlawka350Band0Box0490_15.Valid model_relativeHlawka350Band0Box0490 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka350Band0Box0490_15 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_16_valid : leaf_relativeHlawka350Band0Box0490_16.Valid model_relativeHlawka350Band0Box0490 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka350Band0Box0490_16 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_17_valid : leaf_relativeHlawka350Band0Box0490_17.Valid model_relativeHlawka350Band0Box0490 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka350Band0Box0490_17 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_18_valid : leaf_relativeHlawka350Band0Box0490_18.Valid model_relativeHlawka350Band0Box0490 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka350Band0Box0490_18 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_19_valid : leaf_relativeHlawka350Band0Box0490_19.Valid model_relativeHlawka350Band0Box0490 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka350Band0Box0490_19 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_20_valid : leaf_relativeHlawka350Band0Box0490_20.Valid model_relativeHlawka350Band0Box0490 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=(((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 0 true false) leaf_relativeHlawka350Band0Box0490_20 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_21_valid : leaf_relativeHlawka350Band0Box0490_21.Valid model_relativeHlawka350Band0Box0490 ((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=(((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka350Band0Box0490_21 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_22_valid : leaf_relativeHlawka350Band0Box0490_22.Valid model_relativeHlawka350Band0Box0490 ((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=(((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka350Band0Box0490_22 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_23_valid : leaf_relativeHlawka350Band0Box0490_23.Valid model_relativeHlawka350Band0Box0490 (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka350Band0Box0490_23 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_24_valid : leaf_relativeHlawka350Band0Box0490_24.Valid model_relativeHlawka350Band0Box0490 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka350Band0Box0490_24 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_25_valid : leaf_relativeHlawka350Band0Box0490_25.Valid model_relativeHlawka350Band0Box0490 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=(((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka350Band0Box0490_25 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_26_valid : leaf_relativeHlawka350Band0Box0490_26.Valid model_relativeHlawka350Band0Box0490 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka350Band0Box0490_26 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_27_valid : leaf_relativeHlawka350Band0Box0490_27.Valid model_relativeHlawka350Band0Box0490 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka350Band0Box0490_27 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_28_valid : leaf_relativeHlawka350Band0Box0490_28.Valid model_relativeHlawka350Band0Box0490 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=(((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka350Band0Box0490_28 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_29_valid : leaf_relativeHlawka350Band0Box0490_29.Valid model_relativeHlawka350Band0Box0490 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka350Band0Box0490_29 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_30_valid : leaf_relativeHlawka350Band0Box0490_30.Valid model_relativeHlawka350Band0Box0490 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka350Band0Box0490_30 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_31_valid : leaf_relativeHlawka350Band0Box0490_31.Valid model_relativeHlawka350Band0Box0490 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka350Band0Box0490_31 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_32_valid : leaf_relativeHlawka350Band0Box0490_32.Valid model_relativeHlawka350Band0Box0490 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka350Band0Box0490_32 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_33_valid : leaf_relativeHlawka350Band0Box0490_33.Valid model_relativeHlawka350Band0Box0490 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka350Band0Box0490_33 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_34_valid : leaf_relativeHlawka350Band0Box0490_34.Valid model_relativeHlawka350Band0Box0490 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka350Band0Box0490_34 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_35_valid : leaf_relativeHlawka350Band0Box0490_35.Valid model_relativeHlawka350Band0Box0490 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka350Band0Box0490_35 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_36_valid : leaf_relativeHlawka350Band0Box0490_36.Valid model_relativeHlawka350Band0Box0490 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 2 false false) leaf_relativeHlawka350Band0Box0490_36 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_37_valid : leaf_relativeHlawka350Band0Box0490_37.Valid model_relativeHlawka350Band0Box0490 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka350Band0Box0490_37 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_38_valid : leaf_relativeHlawka350Band0Box0490_38.Valid model_relativeHlawka350Band0Box0490 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka350Band0Box0490_38 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_39_valid : leaf_relativeHlawka350Band0Box0490_39.Valid model_relativeHlawka350Band0Box0490 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka350Band0Box0490_39 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_40_valid : leaf_relativeHlawka350Band0Box0490_40.Valid model_relativeHlawka350Band0Box0490 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka350Band0Box0490_40 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_41_valid : leaf_relativeHlawka350Band0Box0490_41.Valid model_relativeHlawka350Band0Box0490 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka350Band0Box0490_41 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_42_valid : leaf_relativeHlawka350Band0Box0490_42.Valid model_relativeHlawka350Band0Box0490 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka350Band0Box0490_42 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_43_valid : leaf_relativeHlawka350Band0Box0490_43.Valid model_relativeHlawka350Band0Box0490 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka350Band0Box0490_43 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_44_valid : leaf_relativeHlawka350Band0Box0490_44.Valid model_relativeHlawka350Band0Box0490 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 2 false true) leaf_relativeHlawka350Band0Box0490_44 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_45_valid : leaf_relativeHlawka350Band0Box0490_45.Valid model_relativeHlawka350Band0Box0490 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka350Band0Box0490_45 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_46_valid : leaf_relativeHlawka350Band0Box0490_46.Valid model_relativeHlawka350Band0Box0490 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka350Band0Box0490_46 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_47_valid : leaf_relativeHlawka350Band0Box0490_47.Valid model_relativeHlawka350Band0Box0490 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka350Band0Box0490_47 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_48_valid : leaf_relativeHlawka350Band0Box0490_48.Valid model_relativeHlawka350Band0Box0490 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka350Band0Box0490_48 (by decide +kernel)
private theorem leaf_relativeHlawka350Band0Box0490_49_valid : leaf_relativeHlawka350Band0Box0490_49.Valid model_relativeHlawka350Band0Box0490 (((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band0Box0490) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka350Band0Box0490_49 (by decide +kernel)

private theorem valid_relativeHlawka350Band0Box0490 : tree_relativeHlawka350Band0Box0490.Valid model_relativeHlawka350Band0Box0490 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka350Band0Box0490_0_valid,⟨leaf_relativeHlawka350Band0Box0490_1_valid,⟨leaf_relativeHlawka350Band0Box0490_2_valid,⟨leaf_relativeHlawka350Band0Box0490_3_valid,⟨leaf_relativeHlawka350Band0Box0490_4_valid,⟨⟨leaf_relativeHlawka350Band0Box0490_5_valid,⟨⟨leaf_relativeHlawka350Band0Box0490_6_valid,⟨⟨leaf_relativeHlawka350Band0Box0490_7_valid,leaf_relativeHlawka350Band0Box0490_8_valid⟩,leaf_relativeHlawka350Band0Box0490_9_valid⟩⟩,⟨leaf_relativeHlawka350Band0Box0490_10_valid,⟨⟨leaf_relativeHlawka350Band0Box0490_11_valid,leaf_relativeHlawka350Band0Box0490_12_valid⟩,leaf_relativeHlawka350Band0Box0490_13_valid⟩⟩⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka350Band0Box0490_14_valid,leaf_relativeHlawka350Band0Box0490_15_valid⟩,leaf_relativeHlawka350Band0Box0490_16_valid⟩,leaf_relativeHlawka350Band0Box0490_17_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka350Band0Box0490_18_valid,leaf_relativeHlawka350Band0Box0490_19_valid⟩,⟨⟨leaf_relativeHlawka350Band0Box0490_20_valid,⟨⟨leaf_relativeHlawka350Band0Box0490_21_valid,leaf_relativeHlawka350Band0Box0490_22_valid⟩,leaf_relativeHlawka350Band0Box0490_23_valid⟩⟩,leaf_relativeHlawka350Band0Box0490_24_valid⟩⟩,⟨leaf_relativeHlawka350Band0Box0490_25_valid,⟨leaf_relativeHlawka350Band0Box0490_26_valid,leaf_relativeHlawka350Band0Box0490_27_valid⟩⟩⟩,⟨⟨leaf_relativeHlawka350Band0Box0490_28_valid,⟨leaf_relativeHlawka350Band0Box0490_29_valid,leaf_relativeHlawka350Band0Box0490_30_valid⟩⟩,leaf_relativeHlawka350Band0Box0490_31_valid⟩⟩,leaf_relativeHlawka350Band0Box0490_32_valid⟩⟩⟩⟩⟩⟩⟩⟩,leaf_relativeHlawka350Band0Box0490_33_valid⟩,⟨leaf_relativeHlawka350Band0Box0490_34_valid,leaf_relativeHlawka350Band0Box0490_35_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka350Band0Box0490_36_valid,⟨leaf_relativeHlawka350Band0Box0490_37_valid,leaf_relativeHlawka350Band0Box0490_38_valid⟩⟩,leaf_relativeHlawka350Band0Box0490_39_valid⟩,leaf_relativeHlawka350Band0Box0490_40_valid⟩⟩,leaf_relativeHlawka350Band0Box0490_41_valid⟩,⟨⟨⟨leaf_relativeHlawka350Band0Box0490_42_valid,leaf_relativeHlawka350Band0Box0490_43_valid⟩,leaf_relativeHlawka350Band0Box0490_44_valid⟩,leaf_relativeHlawka350Band0Box0490_45_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka350Band0Box0490_46_valid,leaf_relativeHlawka350Band0Box0490_47_valid⟩,leaf_relativeHlawka350Band0Box0490_48_valid⟩,leaf_relativeHlawka350Band0Box0490_49_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka350Band0Box0490 (p : ℝ) (hpa : (141/40 : ℝ)≤p) (hpb : p≤(113/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (42190583/32900000 : ℝ) (17065047/8225000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka350Band0Box0490.orders model_relativeHlawka350Band0Box0490.signs := by
    simpa only [model_relativeHlawka350Band0Box0490,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka350Band0Box0490.orders model_relativeHlawka350Band0Box0490.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka350Band0Box0490.orders model_relativeHlawka350Band0Box0490.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka350Band0Box0490.caps j).Valid (141/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka350Band0Box0490_0_valid
    · exact cap_relativeHlawka350Band0Box0490_1_valid
    · exact cap_relativeHlawka350Band0Box0490_2_valid
    · exact cap_relativeHlawka350Band0Box0490_3_valid
    · exact cap_relativeHlawka350Band0Box0490_4_valid
    · exact cap_relativeHlawka350Band0Box0490_5_valid
    · exact cap_relativeHlawka350Band0Box0490_6_valid
    · exact cap_relativeHlawka350Band0Box0490_7_valid
    · exact cap_relativeHlawka350Band0Box0490_8_valid
    · exact cap_relativeHlawka350Band0Box0490_9_valid
    · exact cap_relativeHlawka350Band0Box0490_10_valid
    · exact cap_relativeHlawka350Band0Box0490_11_valid
    · exact cap_relativeHlawka350Band0Box0490_12_valid
    · exact cap_relativeHlawka350Band0Box0490_13_valid
    · exact cap_relativeHlawka350Band0Box0490_14_valid
    · exact cap_relativeHlawka350Band0Box0490_15_valid
    · exact cap_relativeHlawka350Band0Box0490_16_valid
    · exact cap_relativeHlawka350Band0Box0490_17_valid
    · exact cap_relativeHlawka350Band0Box0490_18_valid
    · exact cap_relativeHlawka350Band0Box0490_19_valid
    · exact cap_relativeHlawka350Band0Box0490_20_valid
    · exact cap_relativeHlawka350Band0Box0490_21_valid
    · exact cap_relativeHlawka350Band0Box0490_22_valid
    · exact cap_relativeHlawka350Band0Box0490_23_valid
    · exact cap_relativeHlawka350Band0Box0490_24_valid
    · exact cap_relativeHlawka350Band0Box0490_25_valid
    · exact cap_relativeHlawka350Band0Box0490_26_valid
    · exact cap_relativeHlawka350Band0Box0490_27_valid
  have hExtra : model_relativeHlawka350Band0Box0490.extra.eval (chartPoint p X)≤model_relativeHlawka350Band0Box0490.extra.bound := by
    simp only [model_relativeHlawka350Band0Box0490,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka350Band0Box0490.signs i (model_relativeHlawka350Band0Box0490.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka350Band0Box0490 p (141/40 : ℝ) (113/32:ℚ) (113/81:ℚ) supportGridRelative113d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative113d32n64,support_relativeHlawka350Band0Box0490,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka350Band0Box0490 valid_relativeHlawka350Band0Box0490
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (141/40 : ℝ)≤p) (hb : p≤(113/32 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (42190583/32900000 : ℝ) (17065047/8225000 : ℝ) (730599/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka350Band0Box0490 p ha hb X h he ht

#print axioms solution
