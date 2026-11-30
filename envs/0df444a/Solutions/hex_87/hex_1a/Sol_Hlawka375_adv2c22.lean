-- Prove2me | solution 1 for Hlawka375.adv2c22
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T19:39:47.713559+00:00
-- url     : https://prove2.me/submissions/3b7eab27-1fe4-4681-b0c1-4731a34cffd6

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

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375B2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10211456985149, 10211456985152), (10424054549459, 10424054549462), (10637781423214, 10637781423217),
  (10852626615057, 10852626615060), (11068579401107, 11068579401110), (11285629314657, 11285629314660), (11503766136413, 11503766136416),
  (11722979885234, 11722979885237), (11943260809339, 11943260809342), (12164599377966, 12164599377969), (12386986273429, 12386986273432),
  (12610412383574, 12610412383577), (12834868794593, 12834868794596), (13060346784181, 13060346784184), (13286837815012, 13286837815015),
  (13514333528519, 13514333528522), (13742825738961, 13742825738964), (13972306427752, 13972306427755), (14202767738046, 14202767738049),
  (14434201969563, 14434201969566), (14666601573639, 14666601573642), (14899959148486, 14899959148489), (15134267434653, 15134267434656),
  (15369519310690, 15369519310693), (15605707788974, 15605707788977), (15842826011719, 15842826011722), (16080867247146, 16080867247149),
  (16319824885803, 16319824885806), (16559692437037, 16559692437040), (16800463525598, 16800463525601), (17042131888381, 17042131888384),
  (17284691371295, 17284691371298), (17528135926239, 17528135926242), (17772459608207, 17772459608210), (18017656572496, 18017656572499),
  (18263721072009, 18263721072012), (18510647454669, 18510647454672), (18758430160919, 18758430160922), (19007063721316, 19007063721319),
  (19256542754202, 19256542754205), (19506861963472, 19506861963475), (19758016136402, 19758016136405), (20010000141566, 20010000141569),
  (20262808926819, 20262808926822), (20516437517344, 20516437517347), (20770881013772, 20770881013775), (21026134590361, 21026134590364),
  (21282193493234, 21282193493237), (21539053038676, 21539053038679), (21796708611486, 21796708611489), (22055155663381, 22055155663384),
  (22314389711452, 22314389711455), (22574406336669, 22574406336672), (22835201182428, 22835201182431), (23096769953151, 23096769953154),
  (23359108412923, 23359108412926), (23622212384172, 23622212384175), (23886077746389, 23886077746392), (24150700434888, 24150700434891),
  (24416076439599, 24416076439602), (24682201803901, 24682201803904), (24949072623487, 24949072623490), (25216685045260, 25216685045263),
  (25485035266266, 25485035266269)
]

def supportGridAdverse375B2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375B2N64[i.val]!⟩

theorem supportGridValidAdverse375B2N64 : supportGridAdverse375B2N64.Valid (193/143:ℚ) (193/143:ℚ) := by
  decide +kernel


end HlawkaSchatten.MiddlePrimal

section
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (191/50 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1989571550551/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (671299366847/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (11989571550551/10000000000000 : ℝ) ^ (191/50 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(11989571550551/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(191/50:ℚ)) ⟨11989571550551, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (2666434056849/2000000000000 : ℝ) ^ (191/50 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2666434056849/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(191/50:ℚ)) ⟨2666434056849, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (191/50 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(139607/100000:ℚ),(1938111/1000000:ℚ),(150013/200000:ℚ),(1989571550551/10000000000000:ℚ),(671299366847/5000000000000:ℚ)⟩
private def cap_adv375B2_330_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(200000000079/200000000000:ℚ),(7433/10000000:ℚ),(7433/10000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_0_valid : cap_adv375B2_330_0.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_0) (p:=(191/50:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(443717199/1250000000000:ℚ)⟩,⟨(443717199/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(443717199/1250000000000:ℚ),(443717199/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4994379223571/5000000000000:ℚ),(194731/20000000:ℚ),(74311/100000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_1_valid : cap_adv375B2_330_1.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_1) (p:=(191/50:ℚ)) (caps:=![⟨(443717199/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(443717199/1250000000000:ℚ),(443717199/1250000000000:ℚ)⟩,⟨(12533456031/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12533456031/2500000000000:ℚ),(443717199/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_2 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2498511582981/2500000000000:ℚ),(17207/3125000:ℚ),(2631/25000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_2_valid : cap_adv375B2_330_2.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_2) (p:=(191/50:ℚ)) (caps:=![⟨(443717199/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(443717199/1250000000000:ℚ),(251340033/10000000000000:ℚ)⟩,⟨(1670570697/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1670570697/1000000000000:ℚ),(251340033/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_3 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(199880926579/200000000000:ℚ),(17207/3125000:ℚ),(74311/100000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_3_valid : cap_adv375B2_330_3.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_3) (p:=(191/50:ℚ)) (caps:=![⟨(443717199/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(443717199/1250000000000:ℚ),(443717199/1250000000000:ℚ)⟩,⟨(1670570697/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1670570697/1000000000000:ℚ),(443717199/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_4 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(997818264813/1000000000000:ℚ),(1396687/100000000:ℚ),(5257/50000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_4_valid : cap_adv375B2_330_4.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_4) (p:=(191/50:ℚ)) (caps:=![⟨(1670570697/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1670570697/1000000000000:ℚ),(251340033/10000000000000:ℚ)⟩,⟨(12533456031/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12533456031/2500000000000:ℚ),(251340033/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4993980671827/5000000000000:ℚ),(973637/100000000:ℚ),(138097/100000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_5_valid : cap_adv375B2_330_5.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_5) (p:=(191/50:ℚ)) (caps:=![⟨(443717199/1250000000000:ℚ),(251340033/10000000000000:ℚ)⟩,⟨(443717199/1250000000000:ℚ),(443717199/1250000000000:ℚ)⟩,⟨(12533456031/2500000000000:ℚ),(251340033/10000000000000:ℚ)⟩,⟨(12533456031/2500000000000:ℚ),(443717199/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_6 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4989091323571/5000000000000:ℚ),(1396687/100000000:ℚ),(74239/100000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_6_valid : cap_adv375B2_330_6.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_6) (p:=(191/50:ℚ)) (caps:=![⟨(1670570697/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1670570697/1000000000000:ℚ),(443717199/1250000000000:ℚ)⟩,⟨(12533456031/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12533456031/2500000000000:ℚ),(443717199/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4994379223571/5000000000000:ℚ),(194731/20000000:ℚ),(2631/25000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_7_valid : cap_adv375B2_330_7.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_7) (p:=(191/50:ℚ)) (caps:=![⟨(443717199/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(443717199/1250000000000:ℚ),(251340033/10000000000000:ℚ)⟩,⟨(12533456031/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12533456031/2500000000000:ℚ),(251340033/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_8 : RectangleCap := ⟨⟨(1/8:ℚ),(5/32:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(499756681977/500000000000:ℚ),(399853/100000000:ℚ),(138097/100000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_8_valid : cap_adv375B2_330_8.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_8) (p:=(191/50:ℚ)) (caps:=![⟨(443717199/1250000000000:ℚ),(251340033/10000000000000:ℚ)⟩,⟨(443717199/1250000000000:ℚ),(443717199/1250000000000:ℚ)⟩,⟨(1665031657/2000000000000:ℚ),(251340033/10000000000000:ℚ)⟩,⟨(1665031657/2000000000000:ℚ),(443717199/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_9 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(4997023165083/5000000000000:ℚ),(17207/3125000:ℚ),(149/10000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_9_valid : cap_adv375B2_330_9.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_9) (p:=(191/50:ℚ)) (caps:=![⟨(443717199/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(443717199/1250000000000:ℚ),(17796193/10000000000000:ℚ)⟩,⟨(1670570697/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1670570697/1000000000000:ℚ),(17796193/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_10 : RectangleCap := ⟨⟨(1/8:ℚ),(5/32:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(4997965440083/5000000000000:ℚ),(19993/5000000:ℚ),(149/10000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_10_valid : cap_adv375B2_330_10.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_10) (p:=(191/50:ℚ)) (caps:=![⟨(443717199/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(443717199/1250000000000:ℚ),(17796193/10000000000000:ℚ)⟩,⟨(1665031657/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1665031657/2000000000000:ℚ),(17796193/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_11 : RectangleCap := ⟨⟨(1/8:ℚ),(5/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9995874428511/10000000000000:ℚ),(399859/100000000:ℚ),(19559/100000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_11_valid : cap_adv375B2_330_11.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_11) (p:=(191/50:ℚ)) (caps:=![⟨(443717199/1250000000000:ℚ),(17796193/10000000000000:ℚ)⟩,⟨(443717199/1250000000000:ℚ),(251340033/10000000000000:ℚ)⟩,⟨(1665031657/2000000000000:ℚ),(17796193/10000000000000:ℚ)⟩,⟨(1665031657/2000000000000:ℚ),(251340033/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_12 : RectangleCap := ⟨⟨(5/32:ℚ),(3/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4995581537693/5000000000000:ℚ),(701387/100000000:ℚ),(611/3125000:ℚ)⟩⟩

private theorem cap_adv375B2_330_12_valid : cap_adv375B2_330_12.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_12) (p:=(191/50:ℚ)) (caps:=![⟨(1665031657/2000000000000:ℚ),(17796193/10000000000000:ℚ)⟩,⟨(1665031657/2000000000000:ℚ),(251340033/10000000000000:ℚ)⟩,⟨(1670570697/1000000000000:ℚ),(17796193/10000000000000:ℚ)⟩,⟨(1670570697/1000000000000:ℚ),(251340033/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_13 : RectangleCap := ⟨⟨(5/32:ℚ),(3/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(156112804749/156250000000:ℚ),(175347/25000000:ℚ),(149/10000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_13_valid : cap_adv375B2_330_13.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_13) (p:=(191/50:ℚ)) (caps:=![⟨(1665031657/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1665031657/2000000000000:ℚ),(17796193/10000000000000:ℚ)⟩,⟨(1670570697/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1670570697/1000000000000:ℚ),(17796193/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_14 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9993989877517/10000000000000:ℚ),(550623/100000000:ℚ),(19559/100000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_14_valid : cap_adv375B2_330_14.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_14) (p:=(191/50:ℚ)) (caps:=![⟨(443717199/1250000000000:ℚ),(17796193/10000000000000:ℚ)⟩,⟨(443717199/1250000000000:ℚ),(251340033/10000000000000:ℚ)⟩,⟨(1670570697/1000000000000:ℚ),(17796193/10000000000000:ℚ)⟩,⟨(1670570697/1000000000000:ℚ),(251340033/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_15 : RectangleCap := ⟨⟨(5/32:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4995211327807/5000000000000:ℚ),(5611/800000:ℚ),(138049/100000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_15_valid : cap_adv375B2_330_15.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_15) (p:=(191/50:ℚ)) (caps:=![⟨(1665031657/2000000000000:ℚ),(251340033/10000000000000:ℚ)⟩,⟨(1665031657/2000000000000:ℚ),(443717199/1250000000000:ℚ)⟩,⟨(1670570697/1000000000000:ℚ),(251340033/10000000000000:ℚ)⟩,⟨(1670570697/1000000000000:ℚ),(443717199/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_16 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(15614451761/15625000000:ℚ),(275307/50000000:ℚ),(138097/100000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_16_valid : cap_adv375B2_330_16.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_16) (p:=(191/50:ℚ)) (caps:=![⟨(443717199/1250000000000:ℚ),(251340033/10000000000000:ℚ)⟩,⟨(443717199/1250000000000:ℚ),(443717199/1250000000000:ℚ)⟩,⟨(1670570697/1000000000000:ℚ),(251340033/10000000000000:ℚ)⟩,⟨(1670570697/1000000000000:ℚ),(443717199/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_17 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(2498406170481/2500000000000:ℚ),(275307/50000000:ℚ),(9751/12500000:ℚ)⟩⟩

private theorem cap_adv375B2_330_17_valid : cap_adv375B2_330_17.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_17) (p:=(191/50:ℚ)) (caps:=![⟨(443717199/1250000000000:ℚ),(251340033/10000000000000:ℚ)⟩,⟨(443717199/1250000000000:ℚ),(1182851639/10000000000000:ℚ)⟩,⟨(1670570697/1000000000000:ℚ),(251340033/10000000000000:ℚ)⟩,⟨(1670570697/1000000000000:ℚ),(1182851639/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_18 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(9992498478223/10000000000000:ℚ),(34411/6250000:ℚ),(198187/100000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_18_valid : cap_adv375B2_330_18.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_18) (p:=(191/50:ℚ)) (caps:=![⟨(443717199/1250000000000:ℚ),(1182851639/10000000000000:ℚ)⟩,⟨(443717199/1250000000000:ℚ),(443717199/1250000000000:ℚ)⟩,⟨(1670570697/1000000000000:ℚ),(1182851639/10000000000000:ℚ)⟩,⟨(1670570697/1000000000000:ℚ),(443717199/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_19 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9977386581409/10000000000000:ℚ),(1396661/100000000:ℚ),(137963/100000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_19_valid : cap_adv375B2_330_19.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_19) (p:=(191/50:ℚ)) (caps:=![⟨(1670570697/1000000000000:ℚ),(251340033/10000000000000:ℚ)⟩,⟨(1670570697/1000000000000:ℚ),(443717199/1250000000000:ℚ)⟩,⟨(12533456031/2500000000000:ℚ),(251340033/10000000000000:ℚ)⟩,⟨(12533456031/2500000000000:ℚ),(443717199/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_20 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(200000000079/200000000000:ℚ),(523993/100000000:ℚ),(7433/10000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_20_valid : cap_adv375B2_330_20.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_20) (p:=(191/50:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(443717199/1250000000000:ℚ)⟩,⟨(12533456031/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12533456031/2500000000000:ℚ),(443717199/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_21 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4994379223571/5000000000000:ℚ),(32741/6250000:ℚ),(194731/20000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_21_valid : cap_adv375B2_330_21.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_21) (p:=(191/50:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(443717199/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12533456031/2500000000000:ℚ)⟩,⟨(12533456031/2500000000000:ℚ),(443717199/1250000000000:ℚ)⟩,⟨(12533456031/2500000000000:ℚ),(12533456031/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_22 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4994379223571/5000000000000:ℚ),(74311/100000000:ℚ),(194731/20000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_22_valid : cap_adv375B2_330_22.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_22) (p:=(191/50:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(443717199/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12533456031/2500000000000:ℚ)⟩,⟨(443717199/1250000000000:ℚ),(443717199/1250000000000:ℚ)⟩,⟨(443717199/1250000000000:ℚ),(12533456031/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_23 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247190373803/1250000000000:ℚ),(973401/100000000:ℚ),(973401/100000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_23_valid : cap_adv375B2_330_23.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_23) (p:=(191/50:ℚ)) (caps:=![⟨(443717199/1250000000000:ℚ),(443717199/1250000000000:ℚ)⟩,⟨(443717199/1250000000000:ℚ),(12533456031/2500000000000:ℚ)⟩,⟨(12533456031/2500000000000:ℚ),(443717199/1250000000000:ℚ)⟩,⟨(12533456031/2500000000000:ℚ),(12533456031/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_24 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(523993/100000000:ℚ),(523993/100000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_24_valid : cap_adv375B2_330_24.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_24) (p:=(191/50:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12533456031/2500000000000:ℚ)⟩,⟨(12533456031/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12533456031/2500000000000:ℚ),(12533456031/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_25 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4922750111071/5000000000000:ℚ),(418999/6250000:ℚ),(522067/100000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_25_valid : cap_adv375B2_330_25.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_25) (p:=(191/50:ℚ)) (caps:=![⟨(12533456031/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12533456031/2500000000000:ℚ),(12533456031/2500000000000:ℚ)⟩,⟨(70805242831/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(70805242831/1000000000000:ℚ),(12533456031/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_26 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000002047/2000000000000:ℚ),(903497/25000000:ℚ),(523993/100000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_26_valid : cap_adv375B2_330_26.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_26) (p:=(191/50:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12533456031/2500000000000:ℚ)⟩,⟨(70805242831/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(70805242831/1000000000000:ℚ),(12533456031/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_27 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4922750111071/5000000000000:ℚ),(900279/25000000:ℚ),(418999/6250000:ℚ)⟩⟩

private theorem cap_adv375B2_330_27_valid : cap_adv375B2_330_27.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_27) (p:=(191/50:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12533456031/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(70805242831/1000000000000:ℚ)⟩,⟨(70805242831/1000000000000:ℚ),(12533456031/2500000000000:ℚ)⟩,⟨(70805242831/1000000000000:ℚ),(70805242831/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_28 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2000000002047/2000000000000:ℚ),(903497/25000000:ℚ),(903497/25000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_28_valid : cap_adv375B2_330_28.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_28) (p:=(191/50:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(70805242831/1000000000000:ℚ)⟩,⟨(70805242831/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(70805242831/1000000000000:ℚ),(70805242831/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_29 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1674365452047/2000000000000:ℚ),(36177443/100000000:ℚ),(688329/20000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_29_valid : cap_adv375B2_330_29.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_29) (p:=(191/50:ℚ)) (caps:=![⟨(70805242831/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(70805242831/1000000000000:ℚ),(70805242831/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(70805242831/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_30 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1674365452047/2000000000000:ℚ),(383713/2000000:ℚ),(36177443/100000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_30_valid : cap_adv375B2_330_30.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_30) (p:=(191/50:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(70805242831/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(70805242831/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_31 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1674365452047/2000000000000:ℚ),(688329/20000000:ℚ),(36177443/100000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_31_valid : cap_adv375B2_330_31.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_31) (p:=(191/50:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(70805242831/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(70805242831/1000000000000:ℚ),(70805242831/1000000000000:ℚ)⟩,⟨(70805242831/1000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_32 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2000000002047/2000000000000:ℚ),(4973929/25000000:ℚ),(903497/25000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_32_valid : cap_adv375B2_330_32.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_32) (p:=(191/50:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(70805242831/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(70805242831/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv375B2_330_33 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6859816157529/10000000000000:ℚ),(6985931/20000000:ℚ),(6985931/20000000:ℚ)⟩⟩

private theorem cap_adv375B2_330_33_valid : cap_adv375B2_330_33.Valid (191/50 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv375B2_330_33) (p:=(191/50:ℚ)) (caps:=![⟨(70805242831/1000000000000:ℚ),(70805242831/1000000000000:ℚ)⟩,⟨(70805242831/1000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(70805242831/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv375B2_330 : ChartReplay 64 461 34 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375B2N64 (by decide) (193/143:ℚ) 2160113702457947497507481806308436542387418578512940366719351767311324030673673878507484980218630764885814517595896757003741664410617930739029774531426021368553516819114628745970434634792026436035715252981185841989122668445157937471023477280729762860924759093803487601274095631262076795056884792225359423788185536335292501232374946235973669827512088703497611061593308410637080600865068176769171869415747294561302672560970911035916299932739550193112755795499517948403600218544947144113807687996383023854592511085627220776404433559371865537172916730835192721777079627571220199887435006439116548829640817893818206423472902967036682724403084635197832163144263108083116822305293338594866469273595533599403063397383085120908059271730760685360565785820273852223373828928681841489457813258616045252183524875038178088626466679201750245361020652698137767992803931798846025150379483057572210441719880387433054221586065568149307752016491360577626005921682113406604580085505869041047483171286853851173362529005993958078843705325054799669563302766631676170717857054774543221988630484751828387066150061815583832045254984985953762377957971967673531461374921134318021348307584191199565427428081816401584844261199568922067153572085048855850612314833354857559548411732483423917492300706042739486293737237257128366671576676692519310889682357087979557949113819607862858410238586322406894895892879937041063602239232306456979873570995193568459982696291884291176688651104239897995354399098418771440757754556073084541867935088349149552182977212322155590424269302504862233048318699102983130615105231696698262777071946180719440358839777933279270554189683804191712645994372277940264154358109865292235944325384902974884014995962731497333975353349125565116827006147408044821054336796136168705973489477112337896484216048238621790387059621742813169531350536170339621773475859889096210355593825331705135675841026759042557260484087110160313210173767053406348215219231420074520232016583984028982358114610362619819794891646760452817392441164942384850880319010048830768719929136044371973841089671440359933249244778750022331936894528137593068524554110393592949877514526756147578697621948417026525161140551434156155956133391194787016699487419683827086734674520013227390321879480582634048788049029771109993788724711807668221576471088575969077475779589040115447919908565294884397501358380675538883903208763134046067435509473631279308410172362250346139433940785482776686748004454380126025451850118986771584558703555593611904245363389061311523321263043454638461143678887369256963676390095981513454801272029872834476753901247030302732481319411970775045854435901933617637195066123260406058809600304461525465121860946575662134694215253423078670338854724547417381794095551402896887196707189453392530932236785069129334684348749812130760496283224757376536301530505414931943798865554513715781339783285188746146636801307335972179389985712266267121822017984777670660872810403822977510785951030868753596630863971284108584885608833071609951897753900808426558185599792424323168171217939952824015712032351328522341200367958288659036290604959688795853061997583412154864027716660860233141693195672605295539764258001372909345936182365658964723454067026409471203353272422716818889040782458487169255349708735906581522139816760687375951171727448191778295766697903859433613619977027245358295584587030437454481966617340418392338998061173788097297890075331707528494615780262199340991631691823818462350264157542918250557301701338578512299098474592002762090638775035877317974167508844037143042175312090958704570824734819079548168383337561728089154798526382252447892296636848488932151966957768173889914439374593471365312791262088928100465512471157209387119500040676306224894442612671682519949471284672957567366493952745611750870884048090757811011976495126561255186157748104422787159006756723166475834324675567667217002684541581246484797179509987616381781861243104648302332314315405180670510958672855804856861650261169912995823884505228626520331623832462247474706458502025946834367726171209172756673965487432879765661238046161878024903599527782155445438040161526515867070732355572642471480312565701741066674479928728947314819986958626123133126774676139584261156484852273389486914004303935193658664116916175761960885137504435639395433383664693631622782641329125953301751157780320291883817060379078972576129953215605549765405371874714751019110011438888178916109964085407829828585457349496719584699074747417077438049089646457778761017292710753821304276270022216282099832436525132877464609197441155506297124512899716594556313434115841323243001241555318457191047938006815201339739361533048597484688553809030911465042246946937268642554709571382262074457499260603335274427157756791364413038903371784163847011735023338524865458538987807282089307482316213067918653852567146636171316298568570290296551996463924683261717006495314572527202150318245616307170464256511927338465563940368583458653114670537540421164741670818053189806304675211998995459345285822064141992654941959240756492216991041415240331631323812978221760913351115957777132309980499761031490963704747984581368324389821541882382261367432777902585762804171353796069477365660292143474021467434395600328374711900443118676225114706967040892106660955978927702039473067773023173272481972079764816432781127087655365993125677979040215181741380374505625012476927956279389349113231994752574459164760731599910382100298407026831126194691268389215636448606873365506222892297351991344505079109830637161024788001762641847798061358419796971508906618550960999064065375866138207449462857817606927115558160047375170939502576838959297224044562691437059174576373309742568343148361457542667835322646296368480428868606617768539858584511278905873327205616428626583916380462184326120479204319518287223124130641833035499534221581973310301681924745030627855326022752763823762068011847241156723345964822033663910775237270327218543124520779455096892644863087743067203218498829478994620259593166017772235118872794358257967169025316094025681063402271587153843687514721569900203746875812043979305992661116463119963700234360521100952886871267777271656997123745842394511287466057907352330341833636747281284229174989119871941442262391971255670709895468214617283563439258472281431019418663985306112376559795805494092929217568380248064483278608257454274755857394958016810400815983126502334570395497812653989407518975696255776213967117489000099317410361422938838605789462399015372821761825797968314099464291213567051289312883024913135891523071833576603795341711305597687778902291224642987633116268640452044186582503020260849418346609623465712317502034382587366931102332527845981690476561548104512698618966138732063248890819453859050926581174564485739274684823946719807520076820428894577255916126082018935042223450672872355219972411329444788241952915249223798110288853512707323851894830321113797704336115428960512746289258019163927636615343999446449397593296743894957951989613502812175860509596670364015139489605493049505799425919727903967286504262774983060688085954956211015354453168331929907436751223966305360476177689657091067672325350396135598038863352814158510220497114908920352330679596340261716083340018807932190723079480878170876973890282807624606450124712415031920596584290681669171512129314203334289459957433484124136093244757576344467781082237607321809555198819057511266908608246348066612512183515287001924596686295522680439364567980842854479256633913080752719677070383900214578883805331616164543474054988454342279473521228339923340827474505014177340610514448512678491447433386771151069644257508201745119742618862426530571160183438066227220312169961859620757018883684298396660980284249113319409560741265189414319827042379431157910668481525015986632000970286970122113659396183387768096581542357352871006939653067649787868668645116609889143810964439250039341733166859363602461268864967723093976091966139615116451852380625956118937639115446461688573951868439995325599907006322723617554182928978604081494097710165961197922859089476685764641910451042843679433020789355667655370832396917542490379736100428117510525552068128273272385786804049178928910875939186330980411488190370528664120748599911080051588284626649910826083726938056204843840124721623868354804662545050253997710258973108319801249663162218823829739497325506067483837442152450686922582133042172781617647238530773852388559758639684412162400451623569018737747987135529486332171411916969920055112522982957233926238849597606140464221194965573893651371267460883547460233470644902895874371199770159803685904143530333424537153458127016830818644657293929442805326986376069007064028602213148782823447047046498348456662354982751283577086405474079046305013765954923794495155791703469278322114023912378494282497234665560343252267260839782844518076100514568561622709524395306503741022873921853096331669565253188993441720899470038724981357900052470394693836864665929213484067944160024222198401023092110677583413322551163996583145728328709298133762018036069022929001544667869265861843651086592559220560586670550287948136963770372848162041957696201649664050786565170742758162375590715927471755851601529915938869211056718223333173546400939541472673459691826252961735645595104765795183913611050384637334984037716338670283423612834913977605080614972050941421718606210654702178276667491771506258105268119669766151769847385946867143246962602963463676378384429484907352316724004949778767751350182485432362022970097735442056135385072354365531082986709914230721730314508815126344791918756741793257375528806570255900988779876858062483815315583788594757076829565199071923481290069080061774244877465997274546998030993057811665528764389630655611175719519040872199170366231553660182294338019262508106909327531799312161675410199143848284269576506558774523165714729447300977229133294326197013178028939287407443424270122517450213814452721711793873500200819367073831981534745282989134482171654621449480917100547166775184821718731885587790000182289252384820136293810613400092116185561356907306531524775517113865791600101667058194607208451535469315520487013527441316087058696295514086362360958869023530560599418984778839810274947931549975877980240121304728654754071484709656950736510947994759316114181591161634561396581331202549460976944622730782076393624375229414691049661881948348204308552975578964070125438039561611743383573866920190215221462860349373477617506037193445247080944211578136241884347538595182844889030140005406152449827350182769964870874432451380359739367698674772750230530487420416332900041400601642763245119772372154437722124835565751969859767484776312816265892257615441130922647686311529306973866904239549314408065606354974421510737158764746849174096053512968979967766902118185113509088805720279879051196196703881027924077232357611662122926215909778701240988007569572391014730745526235909797201933745444004325827881423764124489095213373173362278290058819023246556402021697610132579977845225835620136036040701158009585283541202353050897463134075528631321728182751035613343438034970177212315748670187364927645788969859237975096303901120904678108399055377277663346001377350358976690153931169577733727760100997891039370232635405365699732732175424724034106571377836494187090543351327148500789290239876003671901892761379541445290776409025750413340851861183571252321511248743694523187905408966053887887992402704887188662637870817690086872252976768772438583968525538067394869489538477471662331374882015407159984821547791615314258595557928454661739756834164802015460859410670449996467083656209128493888808074657906578692453642550929101360286058365764294201151936180603125231665236107811214812950501440163883922341857039533727914430710597468615383168987269156779852939309509389842134727243632775084357294240179991421487382806752158985598769037721096949629568467926147836639217707617251795970352578304265060817673183130286914709838348875432073359795545367954547013278226205693021103940472607655521799585086973664521857149706027345273452940909483686416 j.val
  caps := ![cap_adv375B2_330_0,cap_adv375B2_330_1,cap_adv375B2_330_2,cap_adv375B2_330_3,cap_adv375B2_330_4,cap_adv375B2_330_5,cap_adv375B2_330_6,cap_adv375B2_330_7,cap_adv375B2_330_8,cap_adv375B2_330_9,cap_adv375B2_330_10,cap_adv375B2_330_11,cap_adv375B2_330_12,cap_adv375B2_330_13,cap_adv375B2_330_14,cap_adv375B2_330_15,cap_adv375B2_330_16,cap_adv375B2_330_17,cap_adv375B2_330_18,cap_adv375B2_330_19,cap_adv375B2_330_20,cap_adv375B2_330_21,cap_adv375B2_330_22,cap_adv375B2_330_23,cap_adv375B2_330_24,cap_adv375B2_330_25,cap_adv375B2_330_26,cap_adv375B2_330_27,cap_adv375B2_330_28,cap_adv375B2_330_29,cap_adv375B2_330_30,cap_adv375B2_330_31,cap_adv375B2_330_32,cap_adv375B2_330_33]
  extra := asRow 0 0

private def leaf_adv375B2_330_0 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4667531780611823636141626967842604220735547670764987178929277382310453519812009717490086316836898167199427102528575229457044848654403483664618085524039514046028022809961506625370940495178555111112934309677882923243133609847614261898818071021572225 (-3359943675319983/625000000000000:ℚ) true)
private def leaf_adv375B2_330_1 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4667796235106108516792262955695317921565349017240885238594906048775925113653459763044117992450538106599996643674743073606563342975188299792947989288449414421352699416206443982136121576288125048975094655130272643503102958913117582097732916468609153 (-6720268186219623/1250000000000000:ℚ) true)
private def leaf_adv375B2_330_2 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4667844161459844609029524628546061450445919615102795189650631900946545220138410152033200102687503685595214751559604343201236126537186557365965124046482489345768077788273807605503967376447561543626243121496737468793691363007504000057439110248075393 (-336016852420934079/62500000000000000:ℚ) true)
private def leaf_adv375B2_330_3 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4667942306297279224575103342239095249071269350817348274279985026534855523418739649283257532208949411023547729309991228678393949908640318899851402842465126460234447430160473979853580963439351650240508409747655119155143960980377023169193461753417857 (-26881913544668031/5000000000000000:ℚ) true)
private def leaf_adv375B2_330_4 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4664218376518103417017787632658561105320637725719483351187756923933435794680234697365657891533720476406261199021199898946879664939703509493667216796932952558387020247040974105279947631086053692777379969348669879849651517700988868394020071922770049 (-268604683077202893/50000000000000000:ℚ) true)
private def leaf_adv375B2_330_5 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4647411281482990629960243392900867438502188730424380398187426434939385429774408182906207228799972273395409709602254129830484096688882991922871699402145626270469339171830623797098653336385462614499937938153317563106669807487140005900841140913987713 (-1338183939460314933/250000000000000000:ℚ) true)
private def leaf_adv375B2_330_6 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4665646243249338596212542458939001414751222520600788140410588799214086862700632666618149702345708432525034285766369487590108385992471789563885563173094557715481824951583240857415136830738395078840157945455526414503555716891874263666708802892861569 (-53737382720335533/10000000000000000:ℚ) true)
private def leaf_adv375B2_330_7 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4667675012687473227265780630932440808909301245125798359245252027939130394326107775915246219295577690433759422379068340822947867870474640121121649319522459006450695071914626527232669826883308773763262600797095472256569619835928258724350761667232001 (-53760748121459733/10000000000000000:ℚ) true)
private def leaf_adv375B2_330_8 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4667899120485053378140284418166395435347838265723088734301963399847935094610971493995593035201824204633732462488044361213974556368819934856157330543284305265678448353764539904601115405977652643003071694302334837414608063751800329218288650125410561 (-672041627958331383/125000000000000000:ℚ) true)
private def leaf_adv375B2_330_9 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4667947229167309416799372040913337529170619754187685852174807871460122730112956774768040073535895858403060301117626765626170214594126816135295224852171831852844250700750141814572346655809851326717747954917031546120208451463750911565351060644921603 (-13440970922193381/2500000000000000:ℚ) true)
private def leaf_adv375B2_330_10 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4665664892852205688722763766499294108114956239806698730016181662409195934675003900827174111293288627955189228978444051535702478027725741538084596900580756589813843952795377886679884616531667830972373965104335560384828041093599740280443625027764483 (-268687981900923123/50000000000000000:ℚ) true)
private def leaf_adv375B2_330_11 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4665632386281844751467251154222111307784308438386627953609410170785744869091158350304884683098556025100566043713068001229767674824062333419641378796102704207505084633186269685363902498825577009238184183864350359557266461712532116592988872851902592 (-1343430543867588693/250000000000000000:ℚ) true)
private def leaf_adv375B2_330_12 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4647801881265942275236298463901489239765829847966117085825754716458553625433215475545120258244974165579732318481606048234479767299606557024967704997278602499126407699325561559855462805745885367460292769861537593696652427447957554824858216930574593 (-6691482020625603/1250000000000000:ℚ) true)
private def leaf_adv375B2_330_13 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4667018577922873724799870179381469758188057667961902883707870964646289324998885710530409203029738379356228054459402018970132203974311246106293172865920071485540378986483179168859298296084394569651513384689249636366380879831854517151022705735471232 (-1343829703551454809/250000000000000000:ℚ) true)
private def leaf_adv375B2_330_14 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4667475805756291701413928601394503809171205802762312633749847942794405376596497195542681744592229916227818082714140068153345124248231507901927841037676916773662755937684597123027459804181728203046466331064262908125275331469772805237173468083196032 (-335990341172781003/62500000000000000:ℚ) true)
private def leaf_adv375B2_330_15 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4667942071874896168201364041211673177621105660072021590997531121684215558118796562439063337350357907703834116200087479790256208539436328484073762848672008242404664701919190516494031590625687965145500223880413649907476595591051725240935011604857096 (-2688191213594951343/500000000000000000:ℚ) true)
private def leaf_adv375B2_330_16 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4667598877507054415307748411865505371463046493105639301293780141436912220126718388061498917808661221216975377411020734869686995846541433747100529116545771780590628966255879992082920131944409203760276265265340387860519812610807903747751433895510280 (-1343996793381434733/250000000000000000:ℚ) true)
private def leaf_adv375B2_330_17 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4667764145286650195229262677164053364943416911579240095257788929209782507040669264752391769230932721012770317193927799742924856939346408521175083555291686975810175856288666586348333688433134032818403292274865370423824370427652962358539679113773320 (-672022199939103249/125000000000000000:ℚ) true)
private def leaf_adv375B2_330_18 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4667652325810242494554569503559244782360012360057616732405216831706796127424763492479598221646027783822730802988280657493053472001804915859321328884249048153503815328091650997886578850309997789945066640557542729720428954023820876011799748186079360 (-672006083955875811/125000000000000000:ℚ) true)
private def leaf_adv375B2_330_19 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4658518813040806104096126471229226256405720314759053606465327966460228512388314190034306550638706005594395456495182626821046166399685548273366942504374110632557562058404819134514727164890290308491216504783781055091878923192098555905384686446018832 (-2682764525884527843/500000000000000000:ℚ) true)
private def leaf_adv375B2_330_20 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4667956371640223462574501560653798440575778391758262545314760434241008254841283227368596012071801878311997869556704973559872454597926425398991963512289398522172005921754524276857873594081501023293252742850551182028763289494887754913802294604431624 (-268819941911448417/50000000000000000:ℚ) true)
private def leaf_adv375B2_330_21 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4667731143824593985035579664688375096242095612344417080972603688363949703958237671829350293483618207916901587778395141728566619355459279087615864574784484350241060503791142924801326799524532696099262344986115160453637840639173347155120442323075336 (-336008719930114677/62500000000000000:ℚ) true)
private def leaf_adv375B2_330_22 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4666693486172339431080838795071350161232153084459028665124735753531173924994496719922395195543509526854307297816000238684556503283465601931603437173023807778045423646033294265800809171596443781994665006924318031518910305790821249960814255837905160 (-2687472200894325603/500000000000000000:ℚ) true)
private def leaf_adv375B2_330_23 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4667663942741638126392872583770882760704598364408342155715508334966862646567982837345184738400266237966614808996100017959832195546553747563392885963189980147706343526672977663215252586680132513175899592339788792985131711488812046444693214556360832 (-672007765344730281/125000000000000000:ℚ) true)
private def leaf_adv375B2_330_24 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4658365370568055638144505578907833842896572867364553236915832298273446999950966611888702099045632946850356123660765457005247543904977763779165846831030106130272984405179378168619476957540560335808268796801356546551243221023976945184011006053810448 (-33533451633188709/6250000000000000:ℚ) true)
private def leaf_adv375B2_330_25 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4665304455415790214855300172164339679809427212904326609048487191936035121094464991377164129039220819952429474955410531444447848903610946305166551881101490517264141878518913209290354278208578692678753934982321628845912570065386191760553539663609984 (-335834034469036863/62500000000000000:ℚ) true)
private def leaf_adv375B2_330_26 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4666275849674617713504939890143656955218007562384813419805947635059712260827217696418345645029430153520813734518368583368854885585252922694585480271507752896781638826998139436586788680293399421747356604985943467925710267454733024191623633884250373 (-268723169071643577/50000000000000000:ℚ) true)
private def leaf_adv375B2_330_27 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4666131679909438452501620082801824301343668751464696647539857273170158747242502896130136923626973966095125311343281035155354385638842836184575729528501915605074544164630578055002873332905076574958001173384338660499800222816292281370836772688162947 (-1343574325210230291/250000000000000000:ℚ) true)
private def leaf_adv375B2_330_28 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4647904558269435764344741804913223215216264211989669710948155596768315880010875883225718395943287445744436745276243229201886067666565860438869930264044187281669503847700187185155173815335689080834668129653350265766491115196815284988188512680247553 (-1338325991241777459/250000000000000000:ℚ) true)
private def leaf_adv375B2_330_29 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4622901275337469805844374138341236630864753619259348408705718476803683197478546894705375521836840970037947098767568790369300926411710136394888446055845502031881689583281976867911808453078429481708754036958157653150906387044009590786694417731125524 (-53245058869458141/10000000000000000:ℚ) true)
private def leaf_adv375B2_330_30 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4667961945683538158914027241240206673488339161760694245082548871518797506682674764937500904699639675525521094123786594468627027251406160028792867701475003267203574493377364452985166240950456873741972594797810061494280410732532410080601625109053570 (-53764052849331033/10000000000000000:ℚ) true)
private def leaf_adv375B2_330_31 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4667010998265843131165012642950960866230033561090171553558417273846847078235268549823955975049281265357497641051925216752645256163096279239381969920353700791842490315050562594037765674506713562051997670094038983871873677799620724707502399491969153 (-671913761213853033/125000000000000000:ℚ) true)
private def leaf_adv375B2_330_32 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4667246983464131308529315410843763717888339602879226923828607335676392588843658870783901564923992517772388747322699075429021676287738703673770471706067467227074595507088027540783465080517291162888727763110402028010946695502649154554155202134462594 (-1343895470009560077/250000000000000000:ℚ) true)
private def leaf_adv375B2_330_33 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4667615495449273837698153067267289660894961712257983210727801758734054238639184412850794851094959486404735309131735446026931584354806577672483417300664764298674495173218049182556824889900326752318936147092272116136030228816935761469430515443839106 (-26880031654025517/5000000000000000:ℚ) true)
private def leaf_adv375B2_330_34 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4667668396766903223210018552844114926768245348997006175400616714442593166058190620603414483631555080947755392664600173024886225167005607582692885422493462464834162059914838365584953800752322156176203876348588117703759043040931635617301160240033922 (-1344016802738725989/250000000000000000:ℚ) true)
private def leaf_adv375B2_330_35 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4667969916044540650100124924730636416455988274271571065657143187504896590170965589848328068899150632562570572692381861654033038573873179652615947696270603683164922645460874786602415909525212737911715059807832853995360793298183238860747908765757569 (-1344103615384850559/250000000000000000:ℚ) true)
private def leaf_adv375B2_330_36 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4667924281820765336623439959216460049824224904405012574188101711381702904397605077631180569236785803874126591575571499547987259882677606315844783964580955284978374132907394435674458477506568252208723547215878370816424584676872572919304081332777090 (-1344090486478542627/250000000000000000:ℚ) true)
private def leaf_adv375B2_330_37 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4665810677527130984934690679880667070210249609247926368949803002556000037275639155431269981990952435617299573086961396270680023442449996514000989883687954524683580573660120688419519051240335969269334908433377156463910048742686921087315793905262722 (-1343481917630178333/250000000000000000:ℚ) true)
private def leaf_adv375B2_330_38 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4647791983432018433774928834283100155052680243787867085490973002939615588425467611879524327623666085943335973844863188887024835146431541089259532423043199585485295675546434385248313322707654227233149483849733737009183901606948748556289227401162882 (-669146780172378351/125000000000000000:ℚ) true)
private def leaf_adv375B2_330_39 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4666285044241394418382952202131543408796004116677981895973018381273265109231581653379624042854738131410539159331315558733278440124545191806703292563747548803166455427028770767694310475530003788367137395133720356163081365536328488652775022663663895 (-1343618471397802041/250000000000000000:ℚ) true)
private def leaf_adv375B2_330_40 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4622740175066894082575310958335022958554859472237503464718738242218017615592986345065639173837473469615137541086908254042238150629727966646962610287490218461402747148449230597132327080220685132682583651549232538926444200851216214258056792196968578 (-6655400389353267/1250000000000000:ℚ) true)
private def leaf_adv375B2_330_41 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4667430067344790803968373539963611609820263624731077387292244200690782751066758701580933414021865296885482029424421196438444167236092801300238742745041737642965781269561216265315602034698079632153644817426921132615393699949893052897541477915001112 (-2687896387493846247/500000000000000000:ℚ) true)
private def leaf_adv375B2_330_42 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4660652160908425359110429659087708265507412211269990086054533065620348784316883431762989909727391435582986977404428200654808537139509519684303111219755743038037421156522991114554264777551701563098281631795286191563870629034187575885776727639425304 (-2683993084825463229/500000000000000000:ℚ) true)
private def leaf_adv375B2_330_43 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4658370475766605691101076078462969749960270677915667349111825939649583091636281542957840580362484627938496989957765467259177259913028621229815822051514175312186437010633880939752184486227832501436031440844048106412819510187063890460062267513602328 (-335334891434555199/62500000000000000:ℚ) true)
private def leaf_adv375B2_330_44 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4649215291950261333333456148619800424551678162563215255954177733515360727487281174728458655363874415855631992854329857536894101194782073052576857333592099751381296989451264656395628616147586263047902725634153558611102076743090499411425632968343832 (-2677406810950476153/500000000000000000:ℚ) true)
private def leaf_adv375B2_330_45 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4666688042363681546210038823981220890735354348784774766425999492760306883912879628109510565067880970965930664877819580201273261086388726302906869580297076739946484684539480396557013951580037730500608088505676127473584279411076005304002986797006976 (-2687469014357610753/500000000000000000:ℚ) true)
private def leaf_adv375B2_330_46 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4663036549100669881324490600244593274220363869817902941815449081625706621414550000832696267282023180192668005022219875892039003575938969608905257866486827886903989264138560452499895237031609270022996394891675497186352021161407075697170025832726656 (-537073240608148227/100000000000000000:ℚ) true)
private def leaf_adv375B2_330_47 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4580161178201769484010723911800203214960408822481095063992943023695355884946029396743128489910906184534100922960166947815058000550152326755957134211806942233366662639552071466433276740909276998202108705481954456875160218789220643481438653668753690 (-2637639708336746133/500000000000000000:ℚ) true)
private def leaf_adv375B2_330_48 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4648633012799296813421624305996537235516609714086397028533420393301594139271208004237359860818999331857032430123405779101278649890309107064600933825032592387738288252490441797008359268473864929949139521073376573100425844925486299971712110481473818 (-267707146714971303/50000000000000000:ℚ) true)
private def leaf_adv375B2_330_49 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4658924806560201679839149117374589716344956633636117229891251320176642867624618779349498085321681960744227888698025702342865376646197029065900625668391071825367478718970790707541449580255340139109495469488083253721934765206384639361912524686868610 (-536599670965924947/100000000000000000:ℚ) true)
private def leaf_adv375B2_330_50 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4657350295605305984641776861137292745321319118294870415560089928739566392912486640845158071781279406314378798586244746725407838097855119428184896342380616361416340337542452961616825829997702516364017827456342092259482046293681434185670494334513282 (-2682091575541142967/500000000000000000:ℚ) true)
private def leaf_adv375B2_330_51 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4562634198077219674392165905651151653415285445330307494090857689910725937350066621896230843672250996257690695148041039327897111328677334026373428491679521891482919140266183070293545332048709427430727967360615551917305824205113402052300975169933442 (-5255092270697583/1000000000000000:ℚ) true)
private def leaf_adv375B2_330_52 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4624507771924097810682989213517009420242950259485084434221792336365269322883381958915207030156813579621052748159786639944980678725751166788417740598641592229269782928799949999160077655402614294332644282482174800771015114150229404502581645908877442 (-2663178160224569799/500000000000000000:ℚ) true)
private def leaf_adv375B2_330_53 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4632822681734173240281148000407548137603659634602903323896301342215380541995677754390179688880536243039732546065520511036134831205517679539125807444948662189383862068618708816806782058681631311730717026537441922000802949016128328619272199317848348 (-53359330735164111/10000000000000000:ℚ) true)
private def leaf_adv375B2_330_54 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4601701365325383164956626329722887439142338170369600988391753220898301860659601384275623321961264303483940233356868454251993116916854271539374485679689471943223064029464987618608371011532258206199254235879541522464201543764207574902006542958952732 (-132502216251678459/25000000000000000:ℚ) true)
private def leaf_adv375B2_330_55 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4247106880745109950710890543224103997614330006153926229549833311009463321068017383170560362532998697848464601879752831114564970105734688670523675448413245890648875399010951412163293449682365736575670592095085647221865114464382193998842449257922844 (-526699780115466261/100000000000000000:ℚ) true)
private def leaf_adv375B2_330_56 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4610810993058746740406226900382150640072549253414978538287112325007885586613823256368402976362710997220956750798458173338993083861178793394727610859715146591738091326780203422939563824423071260821516616898521780031941439339314758585917357558067328 (-53105807477896059/10000000000000000:ℚ) true)
private def leaf_adv375B2_330_57 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4235920114422042084087083881286760970522420666591727275414437547123417601290153436768125349885555146190229174856484476158372511963500510233062047464210892977200419686704461072553626149541712404071083123885021911241755038090477374030015658079387933 (-523667038434665367/100000000000000000:ℚ) true)
private def leaf_adv375B2_330_58 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4369903992663769887811362911754384034057961337424298672733087768214710728291239589054443168662240620942052997317336273650903708745977060336321638635758339043759475750193185516451925720841539252113603165263769831083874897404456509749333132021891202 (-266104166131781007/50000000000000000:ℚ) true)
private def leaf_adv375B2_330_59 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 3747959011779845764103391964189911008312435571602633426439243252974058493432196149051017183405596347306483572730448325561489338565276408197909435657688994995870745407199495559019598904718846010982998315817255121155819676477520878785266044033138973 (-521470369227138537/100000000000000000:ℚ) true)
private def leaf_adv375B2_330_60 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4528945930534152706535042863231304583547997355280181598883663335435800800085202163914905543310322638869398300016464482759530317346302248458333634396351270562259090018390594401074385714036075265308188718106599479648747805191471048617849323863769372 (-521629124916814233/100000000000000000:ℚ) true)
private def leaf_adv375B2_330_61 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4185827645778424508191376846984248422599906508659961379202097511025782730961929241838968418987660748041375488163285963113184849774585020418285303675584167332374330476587771013727713284444182696039948886250444643239277121403860793416216211336560924 (-526515457097708163/100000000000000000:ℚ) true)
private def leaf_adv375B2_330_62 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 2948495780393038611722679370084277458258718973488622387940290709850581537655416624064641833791566234326281222419693982210649004579285585833006171325935113763103352465598013445924738196643434371219630095789283388483012799712537643107155786902372637 (-526930258287515432931/100000000000000000000:ℚ) true)
private def leaf_adv375B2_330_63 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 2117678503265575438253297456467553739266362763781372178269791137122894229481265769305696349170293542739089416298338682116937593628247486988352787046038963226630793407594247688791542451143327110826896035811445513240500354753088617045462459879358749 (-529514561223958260003/100000000000000000000:ℚ) true)
private def leaf_adv375B2_330_64 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4589685551223471034903491095583202576485411658601798634055270603400419904070906381493546327312322546264140415238194907421106149626460248715465808729035500048150510842104358560108645464654103637026491241904963409248586779837812012795714637831962908 (-532540786640866497/100000000000000000:ℚ) true)
private def leaf_adv375B2_330_65 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 3703304986126458047103798433191371581507882270096456435067052437357152586216017019663679431538389668579633348710206327883346162423991591807348304072701784300823080995909436215809581367389573164571025431622830618512815094999990601557319904202162460 (-524898817039070217/100000000000000000:ℚ) true)
private def leaf_adv375B2_330_66 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 3248920618067165499641824715640620005161901543307372034073270001183947243111118624857599258593107749716437139211359743811724645002734543286951293800468339554871473778591895090950524642068389410405779666206066886872327298789547542192665700406755613 (-52337913912245709/10000000000000000:ℚ) true)
private def leaf_adv375B2_330_67 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 3248920618067165499641818932060032570732467791532463198995405857611135771080348073250444851796143169981909331981569545580690848603906002801326301803956358236117290176031393161477190742324206930091413719287326317339244324300371172935212901221630237 (-2616895654933327389/500000000000000000:ℚ) true)
private def leaf_adv375B2_330_68 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 3861924260441362510492454679360140146362851972324503493570592219666572404058002165102238470679428130067672221750280301782758960850846742372369376869573446971242662021384404834711279501493165479819942938652424674391936401573306493556187307861225601 (-256825870988408577/50000000000000000:ℚ) true)
private def leaf_adv375B2_330_69 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 2082740269532589616302367285169716391081064143302209227973661531487789010197027420037280174678237721273579995319335732382914198286119372621215689548039325855252900698673738678282515672611107900413712019564810614763074598482672395148071599851012381 (-523303101277172403/100000000000000000:ℚ) true)
private def leaf_adv375B2_330_70 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4597532553958264445031931879721367857029267231858577675994642208722906614737646151963598317781291789787188603761572559776757048505378520874232835673538720995873006794481907243350113063677733739369631046419099270969832723949421739363951122887811202 (-10590574203402813/2000000000000000:ℚ) true)
private def leaf_adv375B2_330_71 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 3955183865660630618408737193742948440166318899881036224273004157570187357234388563150026623631073669007293748092011191645343213526632855751256576576925056370774376340733499349011081720133726109498325779477705844263312887434990874203978746256244866 (-529617689471428879281/100000000000000000000:ℚ) true)
private def leaf_adv375B2_330_72 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 4136318107459055879003428680735042030122952098307652585627742887715788469680883045862469989625247450350791305406424915518045456841090593573217854501805817080786201148618942907960616782183272194323038279517354438780773148618195677530654732187435297 (-1338528258175874547/250000000000000000:ℚ) true)
private def leaf_adv375B2_330_73 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 2839721971671490124224546919707119173191588753343094012114999090825528324791086335227250327971427384485032598475754613499658420413519290943932062343838218291362141319611066567982707801802689098199235935377950726997087861348769168113883500204884257 (-533131884557418250011/100000000000000000000:ℚ) true)
private def leaf_adv375B2_330_74 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 3193137051198948579659311366963986049783640417546385703699713363091835043011465758184532455544148909730828864939295511341349015880754732296610946415611383605481996822966610645173760644970133473542582161342043851538256252625190503565132614952571009 (-266130721863339297/50000000000000000:ℚ) true)
private def leaf_adv375B2_330_75 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 2603506336180946085378557805586518085754239935157811886182983528569194663389313407146617622305424451622385310474476099852709370168160728511655783720029006804182941431282918489533779764060417621837521745050135923144163052964637359874740712224768289 (-2628514953958492034229/500000000000000000000:ℚ) true)
private def leaf_adv375B2_330_76 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 1781087631607146431460690043516655365637916746039189513848179984371661987239168639031499199131132120697667259206557218386972625619326134089033685822020784715680205642015125078666822354858487394618292016143425273596686749036570544702492249623179553 (-1321033239878932492413/250000000000000000000:ℚ) true)
private def leaf_adv375B2_330_77 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 3457604516856044537588696969320845421731054232120983815404603318190884558587110217028025851140925886819908294886957145792684805347104347442658989732481774409236227557054575021838932903156711863030431901325030961238419937261466124161573121703862402 (-1331591518665651909/250000000000000000:ℚ) true)
private def leaf_adv375B2_330_78 : ReplayLeaf 461 34 := (decodeReplayLeaf 16 2888567912320129406529101409829725825639379316161088452383719414256727242766127510018821764132560544908404264586083781987272782309117541663747574954403568996271284153840617062955423634009028433383616093524406042205215196690752054668973551355003169 (-1339567232575655253/250000000000000000:ℚ) true)

private def tree_adv375B2_330 : ChartTree 461 34 :=
  .split 0 true
    (.split 2 true
      (.split 1 true
        (.split 0 false
          (.split 2 false
            (.split 1 false
              (.split 0 true
                (.split 2 true
                  (.split 1 true
                    (.split 0 false
                      (.split 2 false
                        (.split 1 false
                          (.split 2 true
                            (.split 0 true
                              (.split 1 true
                                (.split 0 false
                                  (.split 2 false
                                    (.split 1 false
                                      (.leaf leaf_adv375B2_330_0)
                                      (.leaf leaf_adv375B2_330_1))
                                    (.split 1 false
                                      (.leaf leaf_adv375B2_330_2)
                                      (.split 2 false
                                        (.split 1 true
                                          (.split 1 false
                                            (.leaf leaf_adv375B2_330_3)
                                            (.leaf leaf_adv375B2_330_4))
                                          (.leaf leaf_adv375B2_330_5))
                                        (.leaf leaf_adv375B2_330_6))))
                                  (.split 1 false
                                    (.split 2 false
                                      (.leaf leaf_adv375B2_330_7)
                                      (.leaf leaf_adv375B2_330_8))
                                    (.split 2 false
                                      (.split 1 true
                                        (.split 0 false
                                          (.split 1 false
                                            (.leaf leaf_adv375B2_330_9)
                                            (.leaf leaf_adv375B2_330_10))
                                          (.leaf leaf_adv375B2_330_11))
                                        (.leaf leaf_adv375B2_330_12))
                                      (.split 1 true
                                        (.split 2 false
                                          (.split 0 true
                                            (.leaf leaf_adv375B2_330_13)
                                            (.split 1 false
                                              (.split 0 false
                                                (.split 2 true
                                                  (.split 1 true
                                                    (.split 0 false
                                                      (.split 2 true
                                                        (.leaf leaf_adv375B2_330_14)
                                                        (.split 1 false
                                                          (.split 2 false
                                                            (.leaf leaf_adv375B2_330_15)
                                                            (.leaf leaf_adv375B2_330_16))
                                                          (.leaf leaf_adv375B2_330_17)))
                                                      (.leaf leaf_adv375B2_330_18))
                                                    (.leaf leaf_adv375B2_330_19))
                                                  (.split 1 true
                                                    (.split 0 false
                                                      (.split 2 true
                                                        (.split 1 false
                                                          (.leaf leaf_adv375B2_330_20)
                                                          (.leaf leaf_adv375B2_330_21))
                                                        (.leaf leaf_adv375B2_330_22))
                                                      (.leaf leaf_adv375B2_330_23))
                                                    (.leaf leaf_adv375B2_330_24)))
                                                (.leaf leaf_adv375B2_330_25))
                                              (.leaf leaf_adv375B2_330_26)))
                                          (.leaf leaf_adv375B2_330_27))
                                        (.leaf leaf_adv375B2_330_28)))))
                                (.leaf leaf_adv375B2_330_29))
                              (.split 1 true
                                (.split 2 false
                                  (.split 1 false
                                    (.leaf leaf_adv375B2_330_30)
                                    (.split 0 false
                                      (.leaf leaf_adv375B2_330_31)
                                      (.leaf leaf_adv375B2_330_32)))
                                  (.split 1 false
                                    (.split 0 false
                                      (.leaf leaf_adv375B2_330_33)
                                      (.leaf leaf_adv375B2_330_34))
                                    (.split 0 false
                                      (.leaf leaf_adv375B2_330_35)
                                      (.split 2 false
                                        (.split 1 true
                                          (.split 1 false
                                            (.leaf leaf_adv375B2_330_36)
                                            (.leaf leaf_adv375B2_330_37))
                                          (.leaf leaf_adv375B2_330_38))
                                        (.leaf leaf_adv375B2_330_39)))))
                                (.leaf leaf_adv375B2_330_40)))
                            (.leaf leaf_adv375B2_330_41))
                          (.leaf leaf_adv375B2_330_42))
                        (.split 1 false
                          (.leaf leaf_adv375B2_330_43)
                          (.leaf leaf_adv375B2_330_44)))
                      (.split 1 false
                        (.leaf leaf_adv375B2_330_45)
                        (.leaf leaf_adv375B2_330_46)))
                    (.leaf leaf_adv375B2_330_47))
                  (.leaf leaf_adv375B2_330_48))
                (.split 2 true
                  (.split 1 true
                    (.split 2 false
                      (.leaf leaf_adv375B2_330_49)
                      (.leaf leaf_adv375B2_330_50))
                    (.leaf leaf_adv375B2_330_51))
                  (.leaf leaf_adv375B2_330_52)))
              (.leaf leaf_adv375B2_330_53))
            (.split 1 false
              (.leaf leaf_adv375B2_330_54)
              (.leaf leaf_adv375B2_330_55)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_adv375B2_330_56)
              (.leaf leaf_adv375B2_330_57))
            (.split 2 false
              (.leaf leaf_adv375B2_330_58)
              (.leaf leaf_adv375B2_330_59))))
        (.split 0 false
          (.split 2 false
            (.leaf leaf_adv375B2_330_60)
            (.leaf leaf_adv375B2_330_61))
          (.split 1 false
            (.leaf leaf_adv375B2_330_62)
            (.leaf leaf_adv375B2_330_63))))
      (.split 1 true
        (.split 0 false
          (.split 1 false
            (.leaf leaf_adv375B2_330_64)
            (.leaf leaf_adv375B2_330_65))
          (.split 2 false
            (.leaf leaf_adv375B2_330_66)
            (.leaf leaf_adv375B2_330_67)))
        (.split 0 false
          (.leaf leaf_adv375B2_330_68)
          (.leaf leaf_adv375B2_330_69))))
    (.split 2 true
      (.split 1 true
        (.split 0 false
          (.split 2 false
            (.leaf leaf_adv375B2_330_70)
            (.leaf leaf_adv375B2_330_71))
          (.split 2 false
            (.leaf leaf_adv375B2_330_72)
            (.leaf leaf_adv375B2_330_73)))
        (.split 0 false
          (.leaf leaf_adv375B2_330_74)
          (.split 2 false
            (.leaf leaf_adv375B2_330_75)
            (.leaf leaf_adv375B2_330_76))))
      (.split 0 false
        (.leaf leaf_adv375B2_330_77)
        (.leaf leaf_adv375B2_330_78)))

private def supportIndex_adv375B2_330 {n : ℕ} (start : ℕ) (h : start+n≤461)
    (j : Fin n) : Fin 461 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv375B2_330_through64 : ∀ j : Fin 64, ((model_adv375B2_330.support (supportIndex_adv375B2_330 0 (by decide) j)).witness).Valid supportGridAdverse375B2N64 (193/143:ℚ) := by
  decide +kernel

private theorem support_adv375B2_330_through128 : ∀ j : Fin 64, ((model_adv375B2_330.support (supportIndex_adv375B2_330 64 (by decide) j)).witness).Valid supportGridAdverse375B2N64 (193/143:ℚ) := by
  decide +kernel

private theorem support_adv375B2_330_through192 : ∀ j : Fin 64, ((model_adv375B2_330.support (supportIndex_adv375B2_330 128 (by decide) j)).witness).Valid supportGridAdverse375B2N64 (193/143:ℚ) := by
  decide +kernel

private theorem support_adv375B2_330_through256 : ∀ j : Fin 64, ((model_adv375B2_330.support (supportIndex_adv375B2_330 192 (by decide) j)).witness).Valid supportGridAdverse375B2N64 (193/143:ℚ) := by
  decide +kernel

private theorem support_adv375B2_330_through320 : ∀ j : Fin 64, ((model_adv375B2_330.support (supportIndex_adv375B2_330 256 (by decide) j)).witness).Valid supportGridAdverse375B2N64 (193/143:ℚ) := by
  decide +kernel

private theorem support_adv375B2_330_through384 : ∀ j : Fin 64, ((model_adv375B2_330.support (supportIndex_adv375B2_330 320 (by decide) j)).witness).Valid supportGridAdverse375B2N64 (193/143:ℚ) := by
  decide +kernel

private theorem support_adv375B2_330_through448 : ∀ j : Fin 64, ((model_adv375B2_330.support (supportIndex_adv375B2_330 384 (by decide) j)).witness).Valid supportGridAdverse375B2N64 (193/143:ℚ) := by
  decide +kernel

private theorem support_adv375B2_330_through461 : ∀ j : Fin 13, ((model_adv375B2_330.support (supportIndex_adv375B2_330 448 (by decide) j)).witness).Valid supportGridAdverse375B2N64 (193/143:ℚ) := by
  decide +kernel

private theorem support_adv375B2_330 : ∀ j, ((model_adv375B2_330.support j).witness).Valid supportGridAdverse375B2N64 (193/143:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv375B2_330 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv375B2_330_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv375B2_330 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv375B2_330_through128 a
    rwa [hEq] at hValid
  by_cases ht192 : j.val<192
  · let a : Fin 64 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_adv375B2_330 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_adv375B2_330_through192 a
    rwa [hEq] at hValid
  by_cases ht256 : j.val<256
  · let a : Fin 64 := ⟨j.val-192,by omega⟩
    have hEq : supportIndex_adv375B2_330 192 (by decide) a=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have hValid := support_adv375B2_330_through256 a
    rwa [hEq] at hValid
  by_cases ht320 : j.val<320
  · let a : Fin 64 := ⟨j.val-256,by omega⟩
    have hEq : supportIndex_adv375B2_330 256 (by decide) a=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have hValid := support_adv375B2_330_through320 a
    rwa [hEq] at hValid
  by_cases ht384 : j.val<384
  · let a : Fin 64 := ⟨j.val-320,by omega⟩
    have hEq : supportIndex_adv375B2_330 320 (by decide) a=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have hValid := support_adv375B2_330_through384 a
    rwa [hEq] at hValid
  by_cases ht448 : j.val<448
  · let a : Fin 64 := ⟨j.val-384,by omega⟩
    have hEq : supportIndex_adv375B2_330 384 (by decide) a=j := by
      apply Fin.ext
      change 384+(j.val-384)=j.val
      omega
    have hValid := support_adv375B2_330_through448 a
    rwa [hEq] at hValid
  by_cases ht461 : j.val<461
  · let a : Fin 13 := ⟨j.val-448,by omega⟩
    have hEq : supportIndex_adv375B2_330 448 (by decide) a=j := by
      apply Fin.ext
      change 448+(j.val-448)=j.val
      omega
    have hValid := support_adv375B2_330_through461 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv375B2_330_0_valid : leaf_adv375B2_330_0.Valid model_adv375B2_330 (((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) leaf_adv375B2_330_0 (by decide +kernel)
private theorem leaf_adv375B2_330_1_valid : leaf_adv375B2_330_1.Valid model_adv375B2_330 (((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_adv375B2_330_1 (by decide +kernel)
private theorem leaf_adv375B2_330_2_valid : leaf_adv375B2_330_2.Valid model_adv375B2_330 (((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_adv375B2_330_2 (by decide +kernel)
private theorem leaf_adv375B2_330_3_valid : leaf_adv375B2_330_3.Valid model_adv375B2_330 ((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 1 false false) leaf_adv375B2_330_3 (by decide +kernel)
private theorem leaf_adv375B2_330_4_valid : leaf_adv375B2_330_4.Valid model_adv375B2_330 ((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv375B2_330_4 (by decide +kernel)
private theorem leaf_adv375B2_330_5_valid : leaf_adv375B2_330_5.Valid model_adv375B2_330 (((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 false false).bisect 1 true true) leaf_adv375B2_330_5 (by decide +kernel)
private theorem leaf_adv375B2_330_6_valid : leaf_adv375B2_330_6.Valid model_adv375B2_330 ((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 false true) leaf_adv375B2_330_6 (by decide +kernel)
private theorem leaf_adv375B2_330_7_valid : leaf_adv375B2_330_7.Valid model_adv375B2_330 (((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_adv375B2_330_7 (by decide +kernel)
private theorem leaf_adv375B2_330_8_valid : leaf_adv375B2_330_8.Valid model_adv375B2_330 (((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_adv375B2_330_8 (by decide +kernel)
private theorem leaf_adv375B2_330_9_valid : leaf_adv375B2_330_9.Valid model_adv375B2_330 ((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv375B2_330_9 (by decide +kernel)
private theorem leaf_adv375B2_330_10_valid : leaf_adv375B2_330_10.Valid model_adv375B2_330 ((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv375B2_330_10 (by decide +kernel)
private theorem leaf_adv375B2_330_11_valid : leaf_adv375B2_330_11.Valid model_adv375B2_330 (((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_adv375B2_330_11 (by decide +kernel)
private theorem leaf_adv375B2_330_12_valid : leaf_adv375B2_330_12.Valid model_adv375B2_330 ((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 1 true true) leaf_adv375B2_330_12 (by decide +kernel)
private theorem leaf_adv375B2_330_13_valid : leaf_adv375B2_330_13.Valid model_adv375B2_330 ((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_adv375B2_330_13 (by decide +kernel)
private theorem leaf_adv375B2_330_14_valid : leaf_adv375B2_330_14.Valid model_adv375B2_330 ((((((((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false) leaf_adv375B2_330_14 (by decide +kernel)
private theorem leaf_adv375B2_330_15_valid : leaf_adv375B2_330_15.Valid model_adv375B2_330 ((((((((((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 2 false false) leaf_adv375B2_330_15 (by decide +kernel)
private theorem leaf_adv375B2_330_16_valid : leaf_adv375B2_330_16.Valid model_adv375B2_330 ((((((((((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 2 false true) leaf_adv375B2_330_16 (by decide +kernel)
private theorem leaf_adv375B2_330_17_valid : leaf_adv375B2_330_17.Valid model_adv375B2_330 (((((((((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_adv375B2_330_17 (by decide +kernel)
private theorem leaf_adv375B2_330_18_valid : leaf_adv375B2_330_18.Valid model_adv375B2_330 (((((((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_adv375B2_330_18 (by decide +kernel)
private theorem leaf_adv375B2_330_19_valid : leaf_adv375B2_330_19.Valid model_adv375B2_330 ((((((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_adv375B2_330_19 (by decide +kernel)
private theorem leaf_adv375B2_330_20_valid : leaf_adv375B2_330_20.Valid model_adv375B2_330 (((((((((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_adv375B2_330_20 (by decide +kernel)
private theorem leaf_adv375B2_330_21_valid : leaf_adv375B2_330_21.Valid model_adv375B2_330 (((((((((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_adv375B2_330_21 (by decide +kernel)
private theorem leaf_adv375B2_330_22_valid : leaf_adv375B2_330_22.Valid model_adv375B2_330 ((((((((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_adv375B2_330_22 (by decide +kernel)
private theorem leaf_adv375B2_330_23_valid : leaf_adv375B2_330_23.Valid model_adv375B2_330 (((((((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 false true) leaf_adv375B2_330_23 (by decide +kernel)
private theorem leaf_adv375B2_330_24_valid : leaf_adv375B2_330_24.Valid model_adv375B2_330 ((((((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true true) leaf_adv375B2_330_24 (by decide +kernel)
private theorem leaf_adv375B2_330_25_valid : leaf_adv375B2_330_25.Valid model_adv375B2_330 ((((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false true) leaf_adv375B2_330_25 (by decide +kernel)
private theorem leaf_adv375B2_330_26_valid : leaf_adv375B2_330_26.Valid model_adv375B2_330 (((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) leaf_adv375B2_330_26 (by decide +kernel)
private theorem leaf_adv375B2_330_27_valid : leaf_adv375B2_330_27.Valid model_adv375B2_330 (((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 false true) leaf_adv375B2_330_27 (by decide +kernel)
private theorem leaf_adv375B2_330_28_valid : leaf_adv375B2_330_28.Valid model_adv375B2_330 ((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true true) leaf_adv375B2_330_28 (by decide +kernel)
private theorem leaf_adv375B2_330_29_valid : leaf_adv375B2_330_29.Valid model_adv375B2_330 ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_adv375B2_330_29 (by decide +kernel)
private theorem leaf_adv375B2_330_30_valid : leaf_adv375B2_330_30.Valid model_adv375B2_330 ((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv375B2_330_30 (by decide +kernel)
private theorem leaf_adv375B2_330_31_valid : leaf_adv375B2_330_31.Valid model_adv375B2_330 (((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_adv375B2_330_31 (by decide +kernel)
private theorem leaf_adv375B2_330_32_valid : leaf_adv375B2_330_32.Valid model_adv375B2_330 (((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_adv375B2_330_32 (by decide +kernel)
private theorem leaf_adv375B2_330_33_valid : leaf_adv375B2_330_33.Valid model_adv375B2_330 (((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false) leaf_adv375B2_330_33 (by decide +kernel)
private theorem leaf_adv375B2_330_34_valid : leaf_adv375B2_330_34.Valid model_adv375B2_330 (((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_adv375B2_330_34 (by decide +kernel)
private theorem leaf_adv375B2_330_35_valid : leaf_adv375B2_330_35.Valid model_adv375B2_330 (((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_adv375B2_330_35 (by decide +kernel)
private theorem leaf_adv375B2_330_36_valid : leaf_adv375B2_330_36.Valid model_adv375B2_330 ((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false false) leaf_adv375B2_330_36 (by decide +kernel)
private theorem leaf_adv375B2_330_37_valid : leaf_adv375B2_330_37.Valid model_adv375B2_330 ((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv375B2_330_37 (by decide +kernel)
private theorem leaf_adv375B2_330_38_valid : leaf_adv375B2_330_38.Valid model_adv375B2_330 (((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true true) leaf_adv375B2_330_38 (by decide +kernel)
private theorem leaf_adv375B2_330_39_valid : leaf_adv375B2_330_39.Valid model_adv375B2_330 ((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false true) leaf_adv375B2_330_39 (by decide +kernel)
private theorem leaf_adv375B2_330_40_valid : leaf_adv375B2_330_40.Valid model_adv375B2_330 ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true true) leaf_adv375B2_330_40 (by decide +kernel)
private theorem leaf_adv375B2_330_41_valid : leaf_adv375B2_330_41.Valid model_adv375B2_330 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv375B2_330_41 (by decide +kernel)
private theorem leaf_adv375B2_330_42_valid : leaf_adv375B2_330_42.Valid model_adv375B2_330 (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_adv375B2_330_42 (by decide +kernel)
private theorem leaf_adv375B2_330_43_valid : leaf_adv375B2_330_43.Valid model_adv375B2_330 (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_adv375B2_330_43 (by decide +kernel)
private theorem leaf_adv375B2_330_44_valid : leaf_adv375B2_330_44.Valid model_adv375B2_330 (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_adv375B2_330_44 (by decide +kernel)
private theorem leaf_adv375B2_330_45_valid : leaf_adv375B2_330_45.Valid model_adv375B2_330 ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv375B2_330_45 (by decide +kernel)
private theorem leaf_adv375B2_330_46_valid : leaf_adv375B2_330_46.Valid model_adv375B2_330 ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_adv375B2_330_46 (by decide +kernel)
private theorem leaf_adv375B2_330_47_valid : leaf_adv375B2_330_47.Valid model_adv375B2_330 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_adv375B2_330_47 (by decide +kernel)
private theorem leaf_adv375B2_330_48_valid : leaf_adv375B2_330_48.Valid model_adv375B2_330 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_adv375B2_330_48 (by decide +kernel)
private theorem leaf_adv375B2_330_49_valid : leaf_adv375B2_330_49.Valid model_adv375B2_330 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_adv375B2_330_49 (by decide +kernel)
private theorem leaf_adv375B2_330_50_valid : leaf_adv375B2_330_50.Valid model_adv375B2_330 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv375B2_330_50 (by decide +kernel)
private theorem leaf_adv375B2_330_51_valid : leaf_adv375B2_330_51.Valid model_adv375B2_330 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_adv375B2_330_51 (by decide +kernel)
private theorem leaf_adv375B2_330_52_valid : leaf_adv375B2_330_52.Valid model_adv375B2_330 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true true) leaf_adv375B2_330_52 (by decide +kernel)
private theorem leaf_adv375B2_330_53_valid : leaf_adv375B2_330_53.Valid model_adv375B2_330 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_adv375B2_330_53 (by decide +kernel)
private theorem leaf_adv375B2_330_54_valid : leaf_adv375B2_330_54.Valid model_adv375B2_330 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_adv375B2_330_54 (by decide +kernel)
private theorem leaf_adv375B2_330_55_valid : leaf_adv375B2_330_55.Valid model_adv375B2_330 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_adv375B2_330_55 (by decide +kernel)
private theorem leaf_adv375B2_330_56_valid : leaf_adv375B2_330_56.Valid model_adv375B2_330 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_adv375B2_330_56 (by decide +kernel)
private theorem leaf_adv375B2_330_57_valid : leaf_adv375B2_330_57.Valid model_adv375B2_330 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_adv375B2_330_57 (by decide +kernel)
private theorem leaf_adv375B2_330_58_valid : leaf_adv375B2_330_58.Valid model_adv375B2_330 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_adv375B2_330_58 (by decide +kernel)
private theorem leaf_adv375B2_330_59_valid : leaf_adv375B2_330_59.Valid model_adv375B2_330 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_adv375B2_330_59 (by decide +kernel)
private theorem leaf_adv375B2_330_60_valid : leaf_adv375B2_330_60.Valid model_adv375B2_330 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 2 false false) leaf_adv375B2_330_60 (by decide +kernel)
private theorem leaf_adv375B2_330_61_valid : leaf_adv375B2_330_61.Valid model_adv375B2_330 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 2 false true) leaf_adv375B2_330_61 (by decide +kernel)
private theorem leaf_adv375B2_330_62_valid : leaf_adv375B2_330_62.Valid model_adv375B2_330 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_adv375B2_330_62 (by decide +kernel)
private theorem leaf_adv375B2_330_63_valid : leaf_adv375B2_330_63.Valid model_adv375B2_330 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_adv375B2_330_63 (by decide +kernel)
private theorem leaf_adv375B2_330_64_valid : leaf_adv375B2_330_64.Valid model_adv375B2_330 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv375B2_330_64 (by decide +kernel)
private theorem leaf_adv375B2_330_65_valid : leaf_adv375B2_330_65.Valid model_adv375B2_330 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv375B2_330_65 (by decide +kernel)
private theorem leaf_adv375B2_330_66_valid : leaf_adv375B2_330_66.Valid model_adv375B2_330 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_adv375B2_330_66 (by decide +kernel)
private theorem leaf_adv375B2_330_67_valid : leaf_adv375B2_330_67.Valid model_adv375B2_330 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_adv375B2_330_67 (by decide +kernel)
private theorem leaf_adv375B2_330_68_valid : leaf_adv375B2_330_68.Valid model_adv375B2_330 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 1 true true).bisect 0 false false) leaf_adv375B2_330_68 (by decide +kernel)
private theorem leaf_adv375B2_330_69_valid : leaf_adv375B2_330_69.Valid model_adv375B2_330 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 1 true true).bisect 0 false true) leaf_adv375B2_330_69 (by decide +kernel)
private theorem leaf_adv375B2_330_70_valid : leaf_adv375B2_330_70.Valid model_adv375B2_330 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_adv375B2_330_70 (by decide +kernel)
private theorem leaf_adv375B2_330_71_valid : leaf_adv375B2_330_71.Valid model_adv375B2_330 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_adv375B2_330_71 (by decide +kernel)
private theorem leaf_adv375B2_330_72_valid : leaf_adv375B2_330_72.Valid model_adv375B2_330 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_adv375B2_330_72 (by decide +kernel)
private theorem leaf_adv375B2_330_73_valid : leaf_adv375B2_330_73.Valid model_adv375B2_330 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_adv375B2_330_73 (by decide +kernel)
private theorem leaf_adv375B2_330_74_valid : leaf_adv375B2_330_74.Valid model_adv375B2_330 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 0 false false) leaf_adv375B2_330_74 (by decide +kernel)
private theorem leaf_adv375B2_330_75_valid : leaf_adv375B2_330_75.Valid model_adv375B2_330 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 2 false false) leaf_adv375B2_330_75 (by decide +kernel)
private theorem leaf_adv375B2_330_76_valid : leaf_adv375B2_330_76.Valid model_adv375B2_330 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 2 false true) leaf_adv375B2_330_76 (by decide +kernel)
private theorem leaf_adv375B2_330_77_valid : leaf_adv375B2_330_77.Valid model_adv375B2_330 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true).bisect 0 false false) leaf_adv375B2_330_77 (by decide +kernel)
private theorem leaf_adv375B2_330_78_valid : leaf_adv375B2_330_78.Valid model_adv375B2_330 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv375B2_330) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true).bisect 0 false true) leaf_adv375B2_330_78 (by decide +kernel)

private theorem valid_adv375B2_330 : tree_adv375B2_330.Valid model_adv375B2_330 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv375B2_330_0_valid,leaf_adv375B2_330_1_valid⟩,⟨leaf_adv375B2_330_2_valid,⟨⟨⟨leaf_adv375B2_330_3_valid,leaf_adv375B2_330_4_valid⟩,leaf_adv375B2_330_5_valid⟩,leaf_adv375B2_330_6_valid⟩⟩⟩,⟨⟨leaf_adv375B2_330_7_valid,leaf_adv375B2_330_8_valid⟩,⟨⟨⟨⟨leaf_adv375B2_330_9_valid,leaf_adv375B2_330_10_valid⟩,leaf_adv375B2_330_11_valid⟩,leaf_adv375B2_330_12_valid⟩,⟨⟨⟨leaf_adv375B2_330_13_valid,⟨⟨⟨⟨⟨⟨leaf_adv375B2_330_14_valid,⟨⟨leaf_adv375B2_330_15_valid,leaf_adv375B2_330_16_valid⟩,leaf_adv375B2_330_17_valid⟩⟩,leaf_adv375B2_330_18_valid⟩,leaf_adv375B2_330_19_valid⟩,⟨⟨⟨⟨leaf_adv375B2_330_20_valid,leaf_adv375B2_330_21_valid⟩,leaf_adv375B2_330_22_valid⟩,leaf_adv375B2_330_23_valid⟩,leaf_adv375B2_330_24_valid⟩⟩,leaf_adv375B2_330_25_valid⟩,leaf_adv375B2_330_26_valid⟩⟩,leaf_adv375B2_330_27_valid⟩,leaf_adv375B2_330_28_valid⟩⟩⟩⟩,leaf_adv375B2_330_29_valid⟩,⟨⟨⟨leaf_adv375B2_330_30_valid,⟨leaf_adv375B2_330_31_valid,leaf_adv375B2_330_32_valid⟩⟩,⟨⟨leaf_adv375B2_330_33_valid,leaf_adv375B2_330_34_valid⟩,⟨leaf_adv375B2_330_35_valid,⟨⟨⟨leaf_adv375B2_330_36_valid,leaf_adv375B2_330_37_valid⟩,leaf_adv375B2_330_38_valid⟩,leaf_adv375B2_330_39_valid⟩⟩⟩⟩,leaf_adv375B2_330_40_valid⟩⟩,leaf_adv375B2_330_41_valid⟩,leaf_adv375B2_330_42_valid⟩,⟨leaf_adv375B2_330_43_valid,leaf_adv375B2_330_44_valid⟩⟩,⟨leaf_adv375B2_330_45_valid,leaf_adv375B2_330_46_valid⟩⟩,leaf_adv375B2_330_47_valid⟩,leaf_adv375B2_330_48_valid⟩,⟨⟨⟨leaf_adv375B2_330_49_valid,leaf_adv375B2_330_50_valid⟩,leaf_adv375B2_330_51_valid⟩,leaf_adv375B2_330_52_valid⟩⟩,leaf_adv375B2_330_53_valid⟩,⟨leaf_adv375B2_330_54_valid,leaf_adv375B2_330_55_valid⟩⟩,⟨⟨leaf_adv375B2_330_56_valid,leaf_adv375B2_330_57_valid⟩,⟨leaf_adv375B2_330_58_valid,leaf_adv375B2_330_59_valid⟩⟩⟩,⟨⟨leaf_adv375B2_330_60_valid,leaf_adv375B2_330_61_valid⟩,⟨leaf_adv375B2_330_62_valid,leaf_adv375B2_330_63_valid⟩⟩⟩,⟨⟨⟨leaf_adv375B2_330_64_valid,leaf_adv375B2_330_65_valid⟩,⟨leaf_adv375B2_330_66_valid,leaf_adv375B2_330_67_valid⟩⟩,⟨leaf_adv375B2_330_68_valid,leaf_adv375B2_330_69_valid⟩⟩⟩,⟨⟨⟨⟨leaf_adv375B2_330_70_valid,leaf_adv375B2_330_71_valid⟩,⟨leaf_adv375B2_330_72_valid,leaf_adv375B2_330_73_valid⟩⟩,⟨leaf_adv375B2_330_74_valid,⟨leaf_adv375B2_330_75_valid,leaf_adv375B2_330_76_valid⟩⟩⟩,⟨leaf_adv375B2_330_77_valid,leaf_adv375B2_330_78_valid⟩⟩⟩

theorem middlePrimal_replay_adv375B2_330 (p : ℝ) (hpa : (191/50 : ℝ)≤p) (hpb : p≤(193/50 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (139607/100000 : ℝ) (1938111/1000000 : ℝ) (150013/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv375B2_330.orders model_adv375B2_330.signs := by
    simpa only [model_adv375B2_330,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv375B2_330.orders model_adv375B2_330.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv375B2_330.orders model_adv375B2_330.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv375B2_330.caps j).Valid (191/50 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv375B2_330_0_valid
    · exact cap_adv375B2_330_1_valid
    · exact cap_adv375B2_330_2_valid
    · exact cap_adv375B2_330_3_valid
    · exact cap_adv375B2_330_4_valid
    · exact cap_adv375B2_330_5_valid
    · exact cap_adv375B2_330_6_valid
    · exact cap_adv375B2_330_7_valid
    · exact cap_adv375B2_330_8_valid
    · exact cap_adv375B2_330_9_valid
    · exact cap_adv375B2_330_10_valid
    · exact cap_adv375B2_330_11_valid
    · exact cap_adv375B2_330_12_valid
    · exact cap_adv375B2_330_13_valid
    · exact cap_adv375B2_330_14_valid
    · exact cap_adv375B2_330_15_valid
    · exact cap_adv375B2_330_16_valid
    · exact cap_adv375B2_330_17_valid
    · exact cap_adv375B2_330_18_valid
    · exact cap_adv375B2_330_19_valid
    · exact cap_adv375B2_330_20_valid
    · exact cap_adv375B2_330_21_valid
    · exact cap_adv375B2_330_22_valid
    · exact cap_adv375B2_330_23_valid
    · exact cap_adv375B2_330_24_valid
    · exact cap_adv375B2_330_25_valid
    · exact cap_adv375B2_330_26_valid
    · exact cap_adv375B2_330_27_valid
    · exact cap_adv375B2_330_28_valid
    · exact cap_adv375B2_330_29_valid
    · exact cap_adv375B2_330_30_valid
    · exact cap_adv375B2_330_31_valid
    · exact cap_adv375B2_330_32_valid
    · exact cap_adv375B2_330_33_valid
  have hExtra : model_adv375B2_330.extra.eval (chartPoint p X)≤model_adv375B2_330.extra.bound := by
    simp only [model_adv375B2_330,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv375B2_330.signs i (model_adv375B2_330.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv375B2_330 p (191/50 : ℝ) (193/50:ℚ) (193/143:ℚ) supportGridAdverse375B2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375B2N64,support_adv375B2_330,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv375B2_330 valid_adv375B2_330
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (191/50 : ℝ)≤p) (hb : p≤(193/50 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,true]]]
    OrderedChart p (139607/100000 : ℝ) (1938111/1000000 : ℝ) (150013/200000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv375B2_330 p ha hb X h

#print axioms solution
