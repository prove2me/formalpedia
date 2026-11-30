-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.hlawka_holds_below
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T03:49:49.400026+00:00
-- url     : https://prove2.me/submissions/4f036c7a-1488-4e61-9f2b-f98489ccb321

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Theorems.hex_0c.hex_87.Thm_HlawkaSchatten_LpThreshold_sorted_critical_scalar_budget
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

open scoped BigOperators NNReal Topology
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

/- Generic coordinate norm and gap facts adapted from accepted Prove2Me
proofs by Ezzeri Esa, bwdaugherty and Yuxuan Xu (Apache-2.0). -/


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


end HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
theorem hlawkaDeficit_eq (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x y z =
      K * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
  unfold hlawkaDeficit pairGapSum pairGap tripleGap
  ring
end HlawkaSchatten.DiagonalConstruction

section
namespace HlawkaSchatten.Threshold

open Set
set_option autoImplicit false

noncomputable def moment (q x : ℝ) : ℝ := |x| ^ q

theorem moment_convex {q : ℝ} (hq : 1 ≤ q) : ConvexOn ℝ univ (moment q) := by
  refine ⟨convex_univ, ?_⟩
  intro a _ b _ s t hs ht hst
  simp only [smul_eq_mul,moment]
  have h : |s*a+t*b| ≤ s*|a|+t*|b| := by
    simpa only [abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] using abs_add_le (s*a) (t*b)
  have hj := (convexOn_rpow hq).2
    (show |a| ∈ Ici 0 from abs_nonneg a) (show |b| ∈ Ici 0 from abs_nonneg b) hs ht hst
  exact (Real.rpow_le_rpow (abs_nonneg _) h (zero_le_one.trans hq)).trans hj

theorem moment_even (q x : ℝ) : moment q (-x) = moment q x := by
  simp [moment]

private theorem paired_mean_of_order {q a b m : ℝ} (hq : 1 ≤ q) (ham : a ≤ m) (hmb : m ≤ b) :
    moment q m + moment q (a+b-m) ≤ moment q a+moment q b := by
  by_cases he : a=b
  · subst b
    have hm : m=a := le_antisymm hmb ham
    rw [hm,show a+a-a=a by ring]
  have hab : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (ham.trans hmb) he)
  let t := (m-a)/(b-a)
  have h0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ham) hab.le
  have h1 : t ≤ 1 := (div_le_iff₀ hab).mpr (by linarith only [hmb])
  have hh : t*(b-a)=m-a := by dsimp [t]; field_simp
  have ha : (1-t)*a+t*b=m := by linarith only [hh]
  have hb : t*a+(1-t)*b=a+b-m := by linarith only [hh]
  have hC := (moment_convex hq).2 (mem_univ a) (mem_univ b)
    (sub_nonneg.mpr h1) h0 (show 1-t+t=1 by ring)
  have hD := (moment_convex hq).2 (mem_univ a) (mem_univ b)
    h0 (sub_nonneg.mpr h1) (show t+(1-t)=1 by ring)
  simp only [smul_eq_mul, ha] at hC
  simp only [smul_eq_mul, hb] at hD
  linarith only [hC,hD]

private theorem paired_mean {q a b m : ℝ} (hq : 1 ≤ q) (hmin : min a b ≤ m) (hmax : m ≤ max a b) :
    moment q m+moment q (a+b-m) ≤ moment q a+moment q b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab] at hmin
    rw [max_eq_right hab] at hmax
    exact paired_mean_of_order hq hmin hmax
  · rw [min_eq_right hba] at hmin
    rw [max_eq_left hba] at hmax
    have hh := paired_mean_of_order hq hmin hmax
    rw [add_comm b a,add_comm (moment q b) (moment q a)] at hh
    exact hh

theorem median_exists (a b c : ℝ) :
    ∃ m : ℝ, (min a b ≤ m ∧ m ≤ max a b) ∧
      (min a c ≤ m ∧ m ≤ max a c) ∧ (min b c ≤ m ∧ m ≤ max b c) := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact ⟨b,⟨(min_le_right ..),le_max_right ..⟩,
        ⟨(min_le_left ..).trans hab,hbc.trans (le_max_right ..)⟩,
        ⟨min_le_left ..,le_max_left ..⟩⟩
    · rcases le_total a c with hac | hca
      · exact ⟨c,⟨(min_le_left ..).trans hac,hcb.trans (le_max_right ..)⟩,
          ⟨min_le_right ..,le_max_right ..⟩,⟨min_le_right ..,le_max_right ..⟩⟩
      · exact ⟨a,⟨min_le_left ..,le_max_left ..⟩,⟨min_le_left ..,le_max_left ..⟩,
          ⟨(min_le_right ..).trans hca,hab.trans (le_max_left ..)⟩⟩
  · rcases le_total a c with hac | hca
    · exact ⟨a,⟨min_le_left ..,le_max_left ..⟩,⟨min_le_left ..,le_max_left ..⟩,
        ⟨(min_le_left ..).trans hba,hac.trans (le_max_right ..)⟩⟩
    · rcases le_total b c with hbc | hcb
      · exact ⟨c,⟨(min_le_right ..).trans hbc,hca.trans (le_max_left ..)⟩,
          ⟨min_le_right ..,le_max_right ..⟩,⟨min_le_right ..,le_max_right ..⟩⟩
      · exact ⟨b,⟨min_le_right ..,le_max_right ..⟩,
          ⟨(min_le_right ..).trans hcb,hba.trans (le_max_left ..)⟩,
          ⟨min_le_left ..,le_max_left ..⟩⟩

theorem half_weight_scalar_budget {q a b c w1 w2 w3 : ℝ} (hq : 1 ≤ q)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (hsum : w1+w2+w3=1/2) :
    ∃ h : ℝ, (1/2)*moment q ((a+b+c-h)/2) + w1*moment q ((a-b-c-h)/2)
      + w2*moment q ((-a+b-c-h)/2) + w3*moment q ((-a-b+c-h)/2) ≤
      (w2+w3)*moment q a+(w1+w3)*moment q b+(w1+w2)*moment q c := by
  obtain ⟨m,hab,hac,hbc⟩ := median_exists a b c
  refine ⟨a+b+c-2*m, ?_⟩
  rw [show (a+b+c-(a+b+c-2*m))/2=m by ring,
      show (a-b-c-(a+b+c-2*m))/2= -(b+c-m) by ring,
      show (-a+b-c-(a+b+c-2*m))/2= -(a+c-m) by ring,
      show (-a-b+c-(a+b+c-2*m))/2= -(a+b-m) by ring]
  simp only [moment_even]
  have h1 := mul_le_mul_of_nonneg_left (paired_mean hq hbc.1 hbc.2) hw1
  have h2 := mul_le_mul_of_nonneg_left (paired_mean hq hac.1 hac.2) hw2
  have h3 := mul_le_mul_of_nonneg_left (paired_mean hq hab.1 hab.2) hw3
  rw [← hsum]
  linarith only [h1,h2,h3]


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

open HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 3000000

def signCenters {E : Type*} [AddCommGroup E] (a b c : E) : Fin 4 → E :=
  ![a+b+c,a-b-c,-a+b-c,-a-b+c]

def ScalarBudget (q : ℝ) (w : Fin 4 → ℝ) (k : ℝ) : Prop :=
  ∃ α : Fin 3 → ℝ, (∀ j, 0 ≤ α j) ∧ (∑ j, α j) ≤ k ∧
    ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
      (∑ i, w i * moment q ((signCenters (x 0) (x 1) (x 2) i-h)/2)) ≤
        ∑ j, α j*moment q (x j)

theorem half_weight_budget {q : ℝ} (hq : 1 ≤ q) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1) (hhalf : w 0=1/2) :
    ScalarBudget q w 1 := by
  let α : Fin 3 → ℝ := ![w 2+w 3,w 1+w 3,w 1+w 2]
  have hs : w 1+w 2+w 3=1/2 := by
    rw [Fin.sum_univ_four,hhalf] at hsum
    linarith only [hsum]
  refine ⟨α,?_,?_,?_⟩
  · intro j
    fin_cases j <;> simp [α] <;> exact add_nonneg (hw _) (hw _)
  · rw [Fin.sum_univ_three]
    change (w 2+w 3)+(w 1+w 3)+(w 1+w 2) ≤ 1
    linarith only [hs]
  · intro x
    obtain ⟨t,ht⟩ := half_weight_scalar_budget (a := x 0) (b := x 1) (c := x 2)
      hq (hw 1) (hw 2) (hw 3) hs
    refine ⟨t,?_⟩
    simpa [signCenters,α,Fin.sum_univ_four,Fin.sum_univ_three,hhalf,
      Matrix.vecHead,Matrix.vecTail,add_assoc] using ht

/-- A scalar budget controls the weighted average radius in every finite dimension. -/
theorem vector_power_budget {ι : Type*} [Fintype ι] {q k : ℝ} (hq : 1 ≤ q)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (hbudget : ScalarBudget q w k) (a b c : ι → ℝ)
    (hn : ∀ j, (∑ i, moment q (![a,b,c] j i)) ≤ 1) :
    ∃ h : ι → ℝ,
      (∑ i, w i*(lpNorm q (fun j => (signCenters a b c i j-h j)/2))^q) ≤ k := by
  classical
  obtain ⟨α,hα,hαsum,hscalar⟩ := hbudget
  let x (i : ι) : Fin 3 → ℝ := fun j => ![a,b,c] j i
  choose h hh using fun i : ι => hscalar (x i)
  let v (i : Fin 4) (j : ι) := (signCenters a b c i j-h j)/2
  have hcoord (j : ι) : (∑ i, w i*moment q (v i j)) ≤ ∑ i, α i*moment q (x j i) := by
    have he (i : Fin 4) : signCenters a b c i j = signCenters (x j 0) (x j 1) (x j 2) i := by
      fin_cases i <;> rfl
    simp_rw [v,he]
    exact hh j
  have hmass (i : Fin 4) : lpNorm q (v i)^q = ∑ j, moment q (v i j) := by
    simpa only [moment,Real.norm_eq_abs] using lpNorm_rpow (by positivity : 0 < q) (v i)
  have hpower : (∑ i, w i*lpNorm q (v i)^q) ≤ k := by
    simp_rw [hmass, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun j _ => hcoord j).trans ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ j, α j*1 := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hn j) (hα j)
      _ ≤ k := by simpa only [mul_one] using hαsum
  exact ⟨h,hpower⟩

theorem vector_weighted_budget {ι : Type*} [Fintype ι] {q k : ℝ} (hq : 1 ≤ q)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (hbudget : ScalarBudget q w k) (a b c : ι → ℝ)
    (hn : ∀ j, (∑ i, moment q (![a,b,c] j i)) ≤ 1) :
    ∃ h : ι → ℝ,
      (∑ i, w i*lpNorm q (fun j => (signCenters a b c i j-h j)/2)) ≤ k^(1/q) := by
  obtain ⟨h,hpower⟩ := vector_power_budget hq hw hsum hbudget a b c hn
  let v (i : Fin 4) (j : ι) := (signCenters a b c i j-h j)/2
  have hmean := Real.arith_mean_le_rpow_mean Finset.univ w (fun i => lpNorm q (v i))
    (fun i _ => hw i) hsum (fun i _ => lpNorm_nonneg q (v i)) hq
  have hpos : 0 ≤ ∑ i, w i*lpNorm q (v i)^q :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (lpNorm_nonneg q _) _)
  exact ⟨h,hmean.trans (Real.rpow_le_rpow hpos hpower (by positivity))⟩

theorem pair_support_identity {ι : Type*} [Fintype ι]
    (f : Fin 4 → ι → ℝ) (hz : ∀ j, f 0 j+f 1 j+f 2 j+f 3 j=0) (a b c h : ι → ℝ) :
    (∑ i, ∑ j, ((signCenters a b c i j-h j)/2)*f i j) =
      ∑ j, (a j*(f 0 j+f 1 j)+b j*(f 0 j+f 2 j)+c j*(f 0 j+f 3 j)) := by
  let v (i : Fin 4) (j : ι) := (signCenters a b c i j-h j)/2
  have he (j : ι) :
      (∑ i : Fin 4, v i j*f i j)=
        a j*(f 0 j+f 1 j)+b j*(f 0 j+f 2 j)+c j*(f 0 j+f 3 j) := by
    rw [Fin.sum_univ_four]
    change ((a j+b j+c j-h j)/2)*f 0 j+((a j-b j-c j-h j)/2)*f 1 j+
      ((-a j+b j-c j-h j)/2)*f 2 j+((-a j-b j+c j-h j)/2)*f 3 j = _
    linear_combination (-(a j+b j+c j+h j)/2)*(hz j)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => he j

theorem pair_support_from_scalar_budget {ι : Type*} [Fintype ι] {p q k : ℝ}
    (hpq : p.HolderConjugate q) (f : Fin 4 → ι → ℝ)
    (hz : ∀ j, f 0 j+f 1 j+f 2 j+f 3 j=0)
    (w : Fin 4 → ℝ) (S : ℝ) (hS : 0 ≤ S)
    (hw : ∀ i, 0 ≤ w i) (hsw : ∑ i, w i=1)
    (hweights : ∀ i, lpNorm p (f i)=S*w i)
    (hbudget : ScalarBudget q w k) (a b c : ι → ℝ)
    (hn : ∀ j, (∑ i, moment q (![a,b,c] j i)) ≤ 1) :
    (∑ j, (a j*(f 0 j+f 1 j)+b j*(f 0 j+f 2 j)+c j*(f 0 j+f 3 j))) ≤ S*k^(1/q) := by
  obtain ⟨h,hh⟩ := vector_weighted_budget hpq.symm.lt.le hw hsw hbudget a b c hn
  let v (i : Fin 4) (j : ι) := (signCenters a b c i j-h j)/2
  rw [← pair_support_identity f hz a b c h]
  calc
    _ ≤ ∑ i, lpNorm p (f i)*lpNorm q (v i) := by
      apply Finset.sum_le_sum
      intro i _
      have H := Real.inner_le_Lp_mul_Lq Finset.univ (v i) (f i) hpq.symm
      simpa only [lpNorm,Real.norm_eq_abs,mul_comm] using H
    _ = S*(∑ i, w i*lpNorm q (v i)) := by
      simp_rw [hweights,mul_assoc,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hS


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

open Set
set_option autoImplicit false

private theorem moment_mul {q r x : ℝ} (hr : 0 ≤ r) :
    moment q (r*x) = r^q*moment q x := by
  unfold moment
  rw [abs_mul, abs_of_nonneg hr, Real.mul_rpow hr (abs_nonneg x)]

private theorem balanced_pair_endpoint {q A B t a b : ℝ} (hq : 1 ≤ q)
    (hB : 0 ≤ B) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hbalance : A*t^(q-1)=B*(2-t)^(q-1)) :
    A*moment q (t*a)+B*moment q (a+b-t*a) ≤
      B*(2-t)^(q-1)*(moment q a+moment q b) := by
  have hd : 0 < 2-t := by linarith only [ht₁]
  have hn : 0 ≤ 1-t := sub_nonneg.mpr ht₁
  let u := (1-t)/(2-t)
  let v := 1/(2-t)
  have hs : u+v=1 := by
    dsimp [u,v]
    field_simp [hd.ne']
    ring
  have hJ := (moment_convex hq).2 (mem_univ a) (mem_univ b)
    (div_nonneg hn hd.le) (one_div_nonneg.mpr hd.le) hs
  simp only [smul_eq_mul] at hJ
  have he : (2-t)*(u*a+v*b)=a+b-t*a := by
    dsimp [u,v]
    field_simp [hd.ne']
    ring
  have hT : t^q = t^(q-1)*t := by
    have hh := Real.rpow_add ht (q-1) 1
    rwa [sub_add_cancel,Real.rpow_one] at hh
  have hD : (2-t)^q = (2-t)^(q-1)*(2-t) := by
    have h := Real.rpow_add hd (q-1) 1
    rw [sub_add_cancel,Real.rpow_one] at h
    exact h
  rw [moment_mul ht.le,← he,moment_mul hd.le]
  have hJ' := mul_le_mul_of_nonneg_left hJ (mul_nonneg hB
    (Real.rpow_nonneg hd.le q))
  calc
    _ ≤ A*t^q*moment q a+B*(2-t)^q*(u*moment q a+v*moment q b) := by
      linarith only [hJ']
    _ = _ := by
      rw [hT,hD,show A*(t^(q-1)*t)=(A*t^(q-1))*t by ring,hbalance]
      dsimp only [u,v]
      field_simp [hd.ne']
      ring

private theorem balanced_pair_between {q A B t a b m : ℝ} (hq : 1 ≤ q)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hbalance : A*t^(q-1)=B*(2-t)^(q-1))
    (ha : a ≤ m) (hb : m ≤ b) :
    A*moment q (t*m)+B*moment q (a+b-t*m) ≤
      B*(2-t)^(q-1)*(moment q a+moment q b) := by
  have h0 := balanced_pair_endpoint (a:=a) (b:=b) hq hB ht ht₁ hbalance
  have h1 := balanced_pair_endpoint (a:=b) (b:=a) hq hB ht ht₁ hbalance
  rw [add_comm b a,add_comm (moment q b) (moment q a)] at h1
  by_cases he : a=b
  · have hm : m=a := le_antisymm (he ▸ hb) ha
    rwa [hm]
  have hba : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) he)
  let v := (m-a)/(b-a)
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr ha) hba.le
  have hv1 : v ≤ 1 := (div_le_iff₀ hba).mpr (by linarith only [hb])
  have hu : 0 ≤ 1-v := sub_nonneg.mpr hv1
  have hv_eq : v*(b-a)=m-a := by dsimp [v]; field_simp
  have hm : (1-v)*a+v*b=m := by linarith only [hv_eq]
  have h01 : (1-v)* (t*a)+v*(t*b)=t*m := by
    rw [← hm]
    ring
  have h02 : (1-v)*(a+b-t*a)+v*(a+b-t*b)=a+b-t*m := by
    rw [← hm]
    ring
  have hsum : 1-v+v=1 := by ring
  have hC := (moment_convex hq).2 (mem_univ (t*a)) (mem_univ (t*b)) hu hv hsum
  have hD := (moment_convex hq).2 (mem_univ (a+b-t*a)) (mem_univ (a+b-t*b)) hu hv hsum
  simp only [smul_eq_mul,h01] at hC
  simp only [smul_eq_mul,h02] at hD
  have hC' := mul_le_mul_of_nonneg_left hC hA
  have hD' := mul_le_mul_of_nonneg_left hD hB
  have h0' := mul_le_mul_of_nonneg_left h0 hu
  have h1' := mul_le_mul_of_nonneg_left h1 hv
  nlinarith only [hC',hD',h0',h1',
    congrArg (fun z : ℝ => z*(B*(2-t)^(q-1)*(moment q a+moment q b))) hsum]

private theorem balanced_sorted_pair {q A B t a b m : ℝ} (hq : 1 ≤ q)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hbalance : A*t^(q-1)=B*(2-t)^(q-1))
    (hlo : min a b ≤ m) (hhi : m ≤ max a b) :
    A*moment q (t*m)+B*moment q (a+b-t*m) ≤
      B*(2-t)^(q-1)*(moment q a+moment q b) := by
  rcases le_total a b with h | h
  · exact balanced_pair_between hq hA hB ht ht₁ hbalance
      (by rwa [min_eq_left h] at hlo) (by rwa [max_eq_right h] at hhi)
  · rw [min_eq_right h] at hlo
    rw [max_eq_left h] at hhi
    have h' := balanced_pair_between (a:=b) (b:=a) (m:=m) hq hA hB ht ht₁ hbalance hlo hhi
    rwa [add_comm b a,add_comm (moment q b) (moment q a)] at h'

theorem balanced_median_budget {q t : ℝ} (hq : 1 ≤ q)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i=1) (hB : 0 < 1-w 0) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hbalance : w 0*t^(q-1)=(1-w 0)*(2-t)^(q-1)) :
    ScalarBudget q w (2*(1-w 0)*(2-t)^(q-1)) := by
  let B := 1-w 0
  let C := (2-t)^(q-1)
  let α : Fin 3 → ℝ := ![C*(w 2+w 3),C*(w 1+w 3),C*(w 1+w 2)]
  have hC : 0 ≤ C := by
    exact Real.rpow_nonneg (by linarith only [ht₁]) _
  have hs : w 1+w 2+w 3=B := by
    rw [Fin.sum_univ_four] at hsum
    dsimp only [B]
    linarith only [hsum]
  refine ⟨α,?_,?_,?_⟩
  · intro j
    fin_cases j <;> simp [α] <;> exact mul_nonneg hC (add_nonneg (hw _) (hw _))
  · rw [Fin.sum_univ_three]
    change C*(w 2+w 3)+C*(w 1+w 3)+C*(w 1+w 2) ≤ 2*B*C
    nlinarith only [congrArg (fun z : ℝ => C*z) hs]
  · intro x
    obtain ⟨m,hab,hac,hbc⟩ := median_exists (x 0) (x 1) (x 2)
    let a := x 0
    let b := x 1
    let c := x 2
    refine ⟨a+b+c-2*t*m,?_⟩
    rw [Fin.sum_univ_three,Fin.sum_univ_four]
    change w 0*moment q ((a+b+c-(a+b+c-2*t*m))/2) +
      w 1*moment q ((a-b-c-(a+b+c-2*t*m))/2) +
      w 2*moment q ((-a+b-c-(a+b+c-2*t*m))/2) +
      w 3*moment q ((-a-b+c-(a+b+c-2*t*m))/2) ≤
        C*(w 2+w 3)*moment q a+C*(w 1+w 3)*moment q b+C*(w 1+w 2)*moment q c
    rw [show (a+b+c-(a+b+c-2*t*m))/2 = t*m by ring,
      show (a-b-c-(a+b+c-2*t*m))/2 = -(b+c-t*m) by ring,
      show (-a+b-c-(a+b+c-2*t*m))/2 = -(a+c-t*m) by ring,
      show (-a-b+c-(a+b+c-2*t*m))/2 = -(a+b-t*m) by ring]
    simp only [moment_even]
    have h1 := balanced_sorted_pair hq (hw 0) hB.le ht ht₁ hbalance hbc.1 hbc.2
    have h2 := balanced_sorted_pair hq (hw 0) hB.le ht ht₁ hbalance hac.1 hac.2
    have h3 := balanced_sorted_pair hq (hw 0) hB.le ht ht₁ hbalance hab.1 hab.2
    have m1 := mul_le_mul_of_nonneg_left h1 (hw 1)
    have m2 := mul_le_mul_of_nonneg_left h2 (hw 2)
    have m3 := mul_le_mul_of_nonneg_left h3 (hw 3)
    refine le_of_mul_le_mul_left ?_ hB
    linear_combination (norm := dsimp [a,b,c,C,B] <;> ring <;> norm_num) m1+m2+m3+
      (- w 0*moment q (t*m)) * hs

private theorem rpow_balance_exists {q A B : ℝ} (hq : 1 < q)
    (hB : 0 < B) (hBA : B ≤ A) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ A*t^(q-1)=B*(2-t)^(q-1) := by
  let r := q-1
  have hr : 0 < r := by dsimp [r]; linarith only [hq]
  have hA : 0 < A := hB.trans_le hBA
  let a := A^(1/r)
  let b := B^(1/r)
  have ha : 0 < a := Real.rpow_pos_of_pos hA _
  have hb : 0 < b := Real.rpow_pos_of_pos hB _
  have hba : b ≤ a := Real.rpow_le_rpow hB.le hBA (by positivity)
  let z := 2/(a+b)
  have hz : 0 < z := by dsimp [z]; positivity
  let t := z*b
  have ht : 0 < t := mul_pos hz hb
  have ht₁ : t ≤ 1 := by
    dsimp [t,z]
    rw [div_mul_eq_mul_div]
    apply (div_le_one (show 0 < a+b by positivity)).2
    linarith only [hba]
  have hrest : 2-t=z*a := by
    dsimp [t,z]
    field_simp [show a+b ≠ 0 by positivity]
    ring
  have ha' : a^r=A := by
    dsimp only [a]
    rw [← Real.rpow_mul hA.le,one_div_mul_cancel hr.ne',Real.rpow_one]
  have hb' : b^r=B := by
    dsimp only [b]
    rw [← Real.rpow_mul hB.le,one_div_mul_cancel hr.ne',Real.rpow_one]
  refine ⟨t,ht,ht₁,?_⟩
  change A*t^r=B*(2-t)^r
  rw [hrest,show t=z*b by rfl,Real.mul_rpow hz.le hb.le,Real.mul_rpow hz.le ha.le,ha',hb']
  ring

private theorem rpow_balance_test {q A B t s : ℝ} (hq : 1 ≤ q) (hB : 0 ≤ B)
    (ht : 0 < t) (ht' : 0 < 2-t) (hs : 0 ≤ s) (hs' : s ≤ 2)
    (hbalance : A*t^(q-1)=B*(2-t)^(q-1)) :
    2*B*(2-t)^(q-1) ≤ A*s^q+B*(2-s)^q := by
  let u := t/2
  let v := (2-t)/2
  have hU : 0 ≤ s/t := div_nonneg hs ht.le
  have hV : 0 ≤ (2-s)/(2-t) := div_nonneg (sub_nonneg.mpr hs') ht'.le
  have hsum : u+v=1 := by dsimp [u,v]; ring
  have hj := (convexOn_rpow hq).2 hU hV (by dsimp [u]; positivity)
    (div_nonneg ht'.le (by norm_num)) hsum
  have he : u*(s/t)+v*((2-s)/(2-t))=1 := by dsimp [u,v]; field_simp [ht.ne',ht'.ne']; ring
  simp only [smul_eq_mul] at hj
  dsimp only [v] at he
  rw [he,Real.one_rpow] at hj
  have hT : t^q=t^(q-1)*t := by
    have hh := Real.rpow_add ht (q-1) 1
    rwa [sub_add_cancel,Real.rpow_one] at hh
  have hD : (2-t)^q=(2-t)^(q-1)*(2-t) := by
    have hh := Real.rpow_add ht' (q-1) 1
    rwa [sub_add_cancel,Real.rpow_one] at hh
  have hA0 : 0 < t^(q-1) := Real.rpow_pos_of_pos ht _
  have hB0 : 0 < (2-t)^(q-1) := Real.rpow_pos_of_pos ht' _
  have hF := mul_le_mul_of_nonneg_left hj (show 0 ≤ 2*B*(2-t)^(q-1) by positivity)
  rw [Real.div_rpow hs ht.le,Real.div_rpow (sub_nonneg.mpr hs') ht'.le,hT,hD] at hF
  calc
    _ ≤ 2*B*(2-t)^(q-1)*(u*(s^q/(t^(q-1)*t))+
      v*((2-s)^q/((2-t)^(q-1)*(2-t)))) := by simpa only [mul_one] using hF
    _ = _ := by
      have hsimp : 2*(A*t^(q-1))*(u*(s^q/(t^(q-1)*t)))=A*s^q := by
        dsimp [u]
        field_simp [hA0.ne',ht.ne']
      rw [mul_add]
      have hleft : 2*B*(2-t)^(q-1)*(u*(s^q/(t^(q-1)*t)))= A*s^q := by
        rw [show 2*B*(2-t)^(q-1)=2*(A*t^(q-1)) by simpa only [mul_assoc] using congrArg (fun x : ℝ => 2*x) hbalance.symm]
        exact hsimp
      have hright : 2*B*(2-t)^(q-1)*(v*((2-s)^q/((2-t)^(q-1)*(2-t))))=B*(2-s)^q := by
        dsimp [v]
        field_simp [hB0.ne',ht'.ne']
      rw [hleft,hright]

theorem ScalarBudget.mono {q k l : ℝ} {w : Fin 4 → ℝ} (h : ScalarBudget q w k) (hkl : k ≤ l) :
    ScalarBudget q w l := by
  obtain ⟨a,ha,hbound,hall⟩ := h
  exact ⟨a,ha,hbound.trans hkl,hall⟩

/-- With one weight at least one half, the scalar budget is at most the moment of its binary test. -/
theorem heavy_weight_budget {q s : ℝ} (hq : 1 < q)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (hh : 1/2 ≤ w 0) (hne : w 0 < 1) (hs : 0 ≤ s) (htwo : s ≤ 2) :
    ScalarBudget q w (w 0*s^q+(1-w 0)*(2-s)^q) := by
  have hB : 0 < 1-w 0 := sub_pos.mpr hne
  obtain ⟨t,ht,ht₁,htb⟩ := rpow_balance_exists hq hB (by linarith only [hh])
  apply (balanced_median_budget hq.le hw hsum hB ht ht₁ htb).mono
  exact rpow_balance_test hq.le hB.le ht (by linarith only [ht₁]) hs htwo htb



end HlawkaSchatten.Threshold
end

section
open scoped BigOperators NNReal

namespace HlawkaSchatten.Threshold

open HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false

noncomputable def sharpWeightFactor (K : ℝ) (i : Fin 4) : ℝ :=
  if i=0 then 1 else 2*K-1

noncomputable def weightedRows {ι : Type*} [Fintype ι] (p K : ℝ) (f : Fin 4 → ι → ℝ) : ℝ :=
  ∑ i, sharpWeightFactor K i*lpNorm p (f i)

noncomputable def weightedFrequency {ι : Type*} [Fintype ι] (p K : ℝ)
    (f : Fin 4 → ι → ℝ) (i : Fin 4) : ℝ :=
  sharpWeightFactor K i*lpNorm p (f i)/weightedRows p K f

noncomputable def weightedScale (K : ℝ) (i : Fin 4) : ℝ :=
  K/sharpWeightFactor K i

noncomputable def weightedMass {ι : Type*} [Fintype ι] (p q K : ℝ) (f : Fin 4 → ι → ℝ) : ℝ :=
  ∑ i, weightedFrequency p K f i*weightedScale K i^q

noncomputable def transformedWeights {ι : Type*} [Fintype ι] (p q K : ℝ)
    (f : Fin 4 → ι → ℝ) (i : Fin 4) : ℝ :=
  weightedFrequency p K f i*weightedScale K i^q/weightedMass p q K f

private theorem factor_pos {K : ℝ} (hK : 1 ≤ K) (i : Fin 4) : 0 < sharpWeightFactor K i := by
  unfold sharpWeightFactor
  split <;> linarith only [hK]

private theorem opt_weights_positive_mass {ι : Type*} [Fintype ι] {p q K : ℝ}
    (hK : 1 ≤ K) (f : Fin 4 → ι → ℝ) (hS : 0 < weightedRows p K f) :
    0 < weightedMass p q K f := by
  have hnonneg (i : Fin 4) : 0 ≤ weightedFrequency p K f i :=
    div_nonneg (mul_nonneg (factor_pos hK i).le (lpNorm_nonneg p _)) hS.le
  have hsum : ∑ i, weightedFrequency p K f i = 1 := by
    unfold weightedFrequency
    rw [← Finset.sum_div]
    exact div_self hS.ne'
  have hsome : ∃ i, 0 < weightedFrequency p K f i := by
    by_contra! hc
    have h := Finset.sum_nonpos (s:=Finset.univ) fun i _ => hc i
    rw [hsum] at h
    norm_num at h
  obtain ⟨i,hi⟩ := hsome
  have hscale (i : Fin 4) : 0 < weightedScale K i :=
    div_pos (by linarith only [hK]) (factor_pos hK i)
  unfold weightedMass
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hnonneg j) (Real.rpow_nonneg (hscale j).le _))
    ⟨i,Finset.mem_univ _,mul_pos hi (Real.rpow_pos_of_pos (hscale i) _)⟩

theorem transformedWeights_probability {ι : Type*} [Fintype ι] {p q K : ℝ}
    (hK : 1 ≤ K) (f : Fin 4 → ι → ℝ) (hS : 0 < weightedRows p K f) :
    (∀ i, 0 ≤ transformedWeights p q K f i) ∧ (∑ i, transformedWeights p q K f i)=1 := by
  have hZ : 0 < weightedMass p q K f := opt_weights_positive_mass hK f hS
  constructor
  · intro i
    have hfac := factor_pos hK i
    have hK0 : 0 < K := by linarith only [hK]
    have hN := lpNorm_nonneg p (f i)
    exact div_nonneg (mul_nonneg (div_nonneg (mul_nonneg hfac.le hN) hS.le)
      (Real.rpow_nonneg (div_nonneg hK0.le hfac.le) q)) hZ.le
  · unfold transformedWeights
    rw [← Finset.sum_div]
    exact div_self hZ.ne'

theorem transformed_budget_cap {ι : Type*} [Fintype ι] {p q K : ℝ}
    (hK : 1 ≤ K) (f : Fin 4 → ι → ℝ) (hS : 0 < weightedRows p K f) :
    1/weightedMass p q K f =
      transformedWeights p q K f 0*(1/K)^q +
      (1-transformedWeights p q K f 0)*(2-1/K)^q := by
  let Z := weightedMass p q K f
  let freq (i : Fin 4) := weightedFrequency p K f i
  let s (i : Fin 4) := weightedScale K i
  let w (i : Fin 4) := transformedWeights p q K f i
  have hZ : 0 < Z := opt_weights_positive_mass hK f hS
  have hpos : 0 < K := by linarith only [hK]
  have hscale (i : Fin 4) : 0 < s i := div_pos hpos (factor_pos hK i)
  have hs : ∑ i, freq i=1 := by
    unfold freq weightedFrequency
    rw [← Finset.sum_div]
    exact div_self hS.ne'
  have hW := (transformedWeights_probability (q:=q) hK f hS).2
  change (∑ i, w i)=1 at hW
  have hitem (i : Fin 4) : w i*(1/s i)^q = freq i/Z := by
    change freq i*(s i)^q/Z*(1/s i)^q = freq i/Z
    rw [Real.div_rpow (by norm_num) (hscale i).le,Real.one_rpow]
    field_simp [hZ.ne',(Real.rpow_pos_of_pos (hscale i) q).ne']
  have hcenter : 1/s 0=1/K := by simp [s,weightedScale,sharpWeightFactor]
  have hother (i : Fin 4) (hi : i≠0) : 1/s i=2-1/K := by
    simp only [s,weightedScale,sharpWeightFactor,if_neg hi]
    field_simp [hpos.ne', (factor_pos hK i).ne'] <;> ring
  have hh : (∑ i, w i*(1/s i)^q)=1/Z := by
    simp_rw [hitem]
    rw [← Finset.sum_div,hs]
  rw [Fin.sum_univ_four] at hh hW
  rw [hcenter,hother 1 (by decide),hother 2 (by decide),hother 3 (by decide)] at hh
  change _ = w 0*(1/K)^q+(1-w 0)*(2-1/K)^q
  linarith only [hh,congrArg (fun z : ℝ => z*(2-1/K)^q) hW]

private theorem norming_direction_exists {ι : Type*} [Fintype ι]
    {p q : ℝ} (hpq : p.HolderConjugate q) (x : ι → ℝ) :
    ∃ a : ι → ℝ, (∑ j, moment q (a j)) ≤ 1 ∧
      (∑ j, a j*x j)=lpNorm p x := by
  let v (i : ι) : ℝ≥0 := ⟨|x i|,abs_nonneg _⟩
  obtain ⟨g,hg,hG⟩ := (NNReal.isGreatest_Lp Finset.univ v hpq).1
  let a (i : ι) : ℝ := if 0 ≤ x i then (g i : ℝ) else -(g i : ℝ)
  have habs (i : ι) : |a i|=(g i : ℝ) := by
    by_cases h : 0 ≤ x i
    · simp [a,h,abs_of_nonneg (NNReal.coe_nonneg _)]
    · simp [a,h,abs_of_nonneg (NNReal.coe_nonneg _)]
  have hmul (i : ι) : a i*x i=(v i : ℝ)*(g i : ℝ) := by
    change a i*x i= |x i| * (g i : ℝ)
    by_cases h : 0 ≤ x i
    · simp [a,h,abs_of_nonneg h,mul_comm]
    · have hh := lt_of_not_ge h
      simp [a,h,abs_of_neg hh,mul_comm]
  refine ⟨a,?_,?_⟩
  · unfold moment
    simp_rw [habs]
    exact_mod_cast hg
  · simp_rw [hmul]
    have hG' := congrArg (fun t : ℝ≥0 => (t : ℝ)) hG
    simp only [NNReal.coe_rpow,NNReal.coe_sum,NNReal.coe_mul] at hG'
    have hv (i : ι) : (v i : ℝ)=|x i| := rfl
    simp_rw [hv] at hG' ⊢
    simpa only [lpNorm,Real.norm_eq_abs] using hG'

/-- A scalar budget at the transformed weights certifies the weighted sum of the three pair norms. -/
theorem sharp_pairs_of_transformed_budget {ι : Type*} [Fintype ι]
    {p q K : ℝ} (hpq : p.HolderConjugate q) (hK : 1 ≤ K)
    (f : Fin 4 → ι → ℝ) (hz : ∀ j, f 0 j+f 1 j+f 2 j+f 3 j=0)
    (hS : 0 < weightedRows p K f)
    (hb : ScalarBudget q (transformedWeights p q K f) (1/weightedMass p q K f)) :
    K*(lpNorm p (f 0+f 1)+lpNorm p (f 0+f 2)+lpNorm p (f 0+f 3)) ≤ weightedRows p K f := by
  classical
  have hK0 : 0 < K := by linarith only [hK]
  let S := weightedRows p K f
  let Z := weightedMass p q K f
  let freq (i : Fin 4) := weightedFrequency p K f i
  let s (i : Fin 4) := weightedScale K i
  let w (i : Fin 4) := transformedWeights p q K f i
  have hZ : 0 < Z := opt_weights_positive_mass hK f hS
  have hfreq (i : Fin 4) : 0 ≤ freq i :=
    div_nonneg (mul_nonneg (factor_pos hK i).le (lpNorm_nonneg p _)) hS.le
  have hfreq_sum : (∑ i, freq i)=1 := by
    unfold freq weightedFrequency
    rw [← Finset.sum_div]
    exact div_self hS.ne'
  have hscale (i : Fin 4) : 0 < s i := div_pos hK0 (factor_pos hK i)
  have hw := transformedWeights_probability (q:=q) hK f hS
  obtain ⟨a,ha,ha'⟩ := norming_direction_exists hpq (f 0+f 1)
  obtain ⟨b,hb',hb''⟩ := norming_direction_exists hpq (f 0+f 2)
  obtain ⟨c,hc,hc'⟩ := norming_direction_exists hpq (f 0+f 3)
  have hn (j : Fin 3) : (∑ i, moment q (![a,b,c] j i))≤1 := by
    fin_cases j
    · exact ha
    · exact hb'
    · exact hc
  obtain ⟨h,hh⟩ := vector_power_budget hpq.symm.lt.le hw.1 hw.2 hb a b c hn
  let v (i : Fin 4) (j : ι) := (signCenters a b c i j-h j)/2
  let d (i : Fin 4) := s i*lpNorm q (v i)
  have hd (i : Fin 4) : 0 ≤ d i := mul_nonneg (hscale i).le (lpNorm_nonneg q _)
  have hPower : (∑ i, freq i*(d i)^q)≤1 := by
    change (∑ i, w i*(lpNorm q (v i))^q)≤1/Z at hh
    have hterm (i : Fin 4) : Z*(w i*(lpNorm q (v i))^q)=freq i*(d i)^q := by
      dsimp only [d]
      rw [Real.mul_rpow (hscale i).le (lpNorm_nonneg q _)]
      change Z*(freq i*(s i)^q/Z*(lpNorm q (v i))^q)=_
      field_simp [hZ.ne']
    simp_rw [← hterm]
    rw [← Finset.mul_sum]
    calc
      _ ≤ Z*(1/Z) := mul_le_mul_of_nonneg_left hh hZ.le
      _ = 1 := by field_simp [hZ.ne']
  have hm := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ freq d
    (fun i _ => hfreq i) hfreq_sum (fun i _ => hd i) hpq.symm.lt.le
  have hfinal := (Real.rpow_le_rpow_iff (Finset.sum_nonneg fun i _ => mul_nonneg (hfreq i) (hd i))
    (by norm_num : (0:ℝ) ≤ 1) hpq.symm.pos).mp (by simpa only [Real.one_rpow] using hm.trans hPower)
  have hterm (i : Fin 4) : K*lpNorm p (f i)*lpNorm q (v i)=S*(freq i*d i) := by
    dsimp only [freq,weightedFrequency,d,s,weightedScale]
    field_simp [hS.ne',(factor_pos hK i).ne'] <;> rfl
  have hPair := pair_support_identity f hz a b c h
  change (∑ i, ∑ j, v i j*f i j) =
      (∑ j, (a j*(f 0 j+f 1 j)+b j*(f 0 j+f 2 j)+c j*(f 0 j+f 3 j))) at hPair
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hPair
  change (∑ i, ∑ j, v i j*f i j) = (∑ j, a j*(f 0+f 1) j)+(∑ j, b j*(f 0+f 2) j)+
    (∑ j, c j*(f 0+f 3) j) at hPair
  rw [ha',hb'',hc'] at hPair
  rw [← hPair, Finset.mul_sum]
  calc
    _ ≤ ∑ i, K*lpNorm p (f i)*lpNorm q (v i) := by
      apply Finset.sum_le_sum
      intro i _
      have H := Real.inner_le_Lp_mul_Lq Finset.univ (v i) (f i) hpq.symm
      have H' : (∑ j, v i j*f i j)≤lpNorm p (f i)*lpNorm q (v i) := by
        simpa only [lpNorm,Real.norm_eq_abs,mul_comm] using H
      exact (mul_le_mul_of_nonneg_left H' hK0.le).trans_eq (mul_assoc _ _ _).symm
    _ ≤ S := by
      simp_rw [hterm]
      rw [← Finset.mul_sum]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hfinal hS.le


end HlawkaSchatten.Threshold

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.Threshold

private theorem frequency_power_factor {ι : Type*} [Fintype ι]
    {p q K : ℝ} (hK : 1 ≤ K) (f : Fin 4 → ι → ℝ) (hS : 0 < weightedRows p K f) (i : Fin 4) :
    weightedFrequency p K f i*weightedScale K i^q =
      (K^q/weightedRows p K f)*(lpNorm p (f i)*(sharpWeightFactor K i)^(1-q)) := by
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hf := factor_pos hK i
  unfold weightedFrequency weightedScale
  rw [Real.div_rpow hK0 hf.le,Real.rpow_sub hf 1 q,Real.rpow_one]
  field_simp [hS.ne',(Real.rpow_pos_of_pos hf q).ne'] <;> ring

private theorem largest_transformed_weight {ι : Type*} [Fintype ι]
    {p q K : ℝ} (hK : 1 ≤ K) (f : Fin 4 → ι → ℝ) (hS : 0 < weightedRows p K f)
    (hrest : 0 < lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3)) :
    transformedWeights p q K f 0 =
      lpNorm p (f 0)/(lpNorm p (f 0)+(2*K-1)^(1-q)*(lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3))) := by
  let R := K^q/weightedRows p K f
  let A := (2*K-1)^(1-q)
  let B := lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3)
  have hR : 0 < R := div_pos (Real.rpow_pos_of_pos (by linarith only [hK]) _) hS
  have hA : 0 < A := Real.rpow_pos_of_pos (by linarith only [hK]) _
  have hZ : weightedMass p q K f = R*(lpNorm p (f 0)+A*B) := by
    unfold weightedMass
    simp_rw [frequency_power_factor hK f hS]
    rw [Fin.sum_univ_four]
    simp only [sharpWeightFactor,ite_true,if_pos rfl,if_neg (by decide : (1:Fin 4)≠0),
      if_neg (by decide : (2:Fin 4)≠0),if_neg (by decide : (3:Fin 4)≠0),Real.one_rpow,mul_one]
    dsimp only [A,B,R]
    ring
  have hd : 0 < lpNorm p (f 0)+A*B := add_pos_of_nonneg_of_pos (lpNorm_nonneg _ _) (mul_pos hA hrest)
  unfold transformedWeights
  rw [frequency_power_factor hK f hS,hZ]
  simp only [sharpWeightFactor,ite_true,if_pos rfl,Real.one_rpow,mul_one]
  change (R*lpNorm p (f 0))/(R*(lpNorm p (f 0)+A*B)) =
    lpNorm p (f 0)/(lpNorm p (f 0)+A*B)
  field_simp [hR.ne',hd.ne'] <;> ring

/-- The case in which the transformed weight of the distinguished vector is at least one half. -/
theorem sharp_pairs_of_unbalanced_norms {ι : Type*} [Fintype ι]
    {p q K : ℝ} (hpq : p.HolderConjugate q) (hK : 1 ≤ K)
    (f : Fin 4 → ι → ℝ) (hz : ∀ j, f 0 j+f 1 j+f 2 j+f 3 j=0)
    (hrest : 0 < lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3))
    (hunbalanced : (2*K-1)^(1-q)*(lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3)) ≤ lpNorm p (f 0)) :
    K*(lpNorm p (f 0+f 1)+lpNorm p (f 0+f 2)+lpNorm p (f 0+f 3)) ≤ weightedRows p K f := by
  have hS : 0 < weightedRows p K f := by
    unfold weightedRows
    rw [Fin.sum_univ_four]
    simp only [sharpWeightFactor,ite_true,if_pos rfl,if_neg (by decide : (1:Fin 4)≠0),
      if_neg (by decide : (2:Fin 4)≠0),if_neg (by decide : (3:Fin 4)≠0),one_mul]
    have hf := mul_pos (by linarith only [hK] : 0 < 2*K-1) hrest
    nlinarith only [hf,lpNorm_nonneg p (f 0)]
  let w := transformedWeights p q K f
  have hw := transformedWeights_probability (q:=q) hK f hS
  have he := largest_transformed_weight hK f hS hrest (q:=q)
  let B := (2*K-1)^(1-q)*(lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3))
  let N := lpNorm p (f 0)
  have hB : 0 < B := mul_pos (Real.rpow_pos_of_pos (by linarith only [hK]) _) hrest
  have hd : 0 < N+B := add_pos_of_nonneg_of_pos (lpNorm_nonneg _ _) hB
  change w 0=N/(N+B) at he
  have hw0 : 1/2 ≤ w 0 := by
    rw [he,le_div_iff₀ hd]
    have h : B ≤ N := hunbalanced
    linarith only [h]
  have hw1 : w 0 < 1 := by
    rw [he,div_lt_iff₀ hd,one_mul]
    linarith only [hB]
  have hs : 0 ≤ 1/K := one_div_nonneg.mpr (by linarith only [hK])
  have ht : 1/K ≤ 2 :=
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hK).trans (by norm_num)
  have hBudget := heavy_weight_budget hpq.symm.lt hw.1 hw.2 hw0 hw1 hs ht
  rw [← transformed_budget_cap (q:=q) hK f hS] at hBudget
  exact sharp_pairs_of_transformed_budget hpq hK f hz hS hBudget

/-- The light transformed weights retain the upper bounds on the individual row norms. -/
theorem transformedWeights_light_domain {ι : Type*} [Fintype ι] {p q K : ℝ}
    (hK : 1≤K) (f : Fin 4 → ι → ℝ) (hS : 0<weightedRows p K f)
    (hrest : 0<lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3))
    (hmax : ∀ i : Fin 4, i≠0 → lpNorm p (f i)≤lpNorm p (f 0))
    (hlight : lpNorm p (f 0) <
      (2*K-1)^(1-q)*(lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3))) :
    let w := transformedWeights p q K f
    w 0<1/2 ∧ ∀ i : Fin 4, i≠0 → w i≤(2*K-1)^(1-q)*w 0 := by
  intro w
  let A := (2*K-1)^(1-q)
  let N := lpNorm p (f 0)
  let B := lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3)
  let C := (K^q/weightedRows p K f)/weightedMass p q K f
  have hA : 0<A := Real.rpow_pos_of_pos (by linarith only [hK]) _
  have hB : 0<A*B := mul_pos hA hrest
  have hN : 0≤N := lpNorm_nonneg _ _
  have hsum : 0<N+A*B := add_pos_of_nonneg_of_pos hN hB
  have hC : 0<C := div_pos (div_pos
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hK) _) hS)
    (opt_weights_positive_mass hK f hS)
  have hex : w 0=N/(N+A*B) := largest_transformed_weight hK f hS hrest
  constructor
  · rw [hex,div_lt_iff₀ hsum]
    change N<A*B at hlight
    linarith only [hlight]
  · intro i hi
    have he (j : Fin 4) : w j=C*(lpNorm p (f j)*(sharpWeightFactor K j)^(1-q)) := by
      dsimp only [w,C,transformedWeights]
      rw [frequency_power_factor hK f hS]
      ring
    rw [he i,he 0]
    simp only [sharpWeightFactor,if_neg hi,ite_true,Real.one_rpow,mul_one]
    change C*(lpNorm p (f i)*A) ≤ A*(C*N)
    rw [show A*(C*N)=C*(N*A) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hmax i hi) hA.le) hC.le


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false

private theorem coordinateNorm_sum_le {ι κ : Type*} [Fintype ι] {p : ℝ} (hp : 1≤p)
    (s : Finset κ) (f : κ → ι → ℝ) :
    lpNorm p (∑ k ∈ s,f k) ≤ ∑ k ∈ s,lpNorm p (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lpNorm_zero (zero_lt_one.trans_le hp)]
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (lpNorm_add hp _ _).trans (add_le_add_right ih _)

private theorem row_norm_at_most_half {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1≤p)
    (f : Fin 4 → ι → ℝ) (hsum : ∑ i,f i=0) (i : Fin 4) :
    2*lpNorm p (f i)≤∑ j,lpNorm p (f j) := by
  let rest := (Finset.univ : Finset (Fin 4)).erase i
  have hvec : (∑ j ∈ rest,f j)+f i=0 := by
    exact (Finset.sum_erase_add _ f (Finset.mem_univ i)).trans hsum
  have hi : f i= -(∑ j ∈ rest,f j) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [add_comm] using hvec
  have hbound : lpNorm p (f i)≤∑ j ∈ rest,lpNorm p (f j) := by
    rw [hi,lpNorm_neg]
    exact coordinateNorm_sum_le hp rest f
  have htotal : (∑ j ∈ rest,lpNorm p (f j))+lpNorm p (f i)=∑ j,lpNorm p (f j) := by
    exact Finset.sum_erase_add _ (fun j => lpNorm p (f j)) (Finset.mem_univ i)
  linarith only [hbound,htotal]

theorem ordinary_pairs_of_scalar_budgets {ι : Type*} [Fintype ι] {p q : ℝ}
    (hpq : p.HolderConjugate q)
    (hbudget : ∀ w : Fin 4 → ℝ, (∀ i,0≤w i) → (∑ i,w i)=1 →
      (∀ i,w i≤1/2) → ScalarBudget q w 1)
    (f : Fin 4 → ι → ℝ) (hz : ∀ j, f 0 j+f 1 j+f 2 j+f 3 j=0) :
    lpNorm p (f 0+f 1)+lpNorm p (f 0+f 2)+lpNorm p (f 0+f 3)≤∑ i,lpNorm p (f i) := by
  let total := ∑ i,lpNorm p (f i)
  have hnorm (i : Fin 4) : lpNorm p (f i)≤total :=
    Finset.single_le_sum (fun j _ => lpNorm_nonneg p (f j)) (Finset.mem_univ i)
  have hvec : ∑ i,f i=0 := by
    ext j
    simpa only [Fin.sum_univ_four,Pi.add_apply,Pi.zero_apply] using hz j
  rcases le_or_gt total 0 with htotal | htotal
  · have hpair (i : Fin 4) : lpNorm p (f 0+f i)≤0 := by
      have H := lpNorm_add hpq.lt.le (f 0) (f i)
      linarith only [H,hnorm 0,hnorm i,htotal]
    have hn : 0≤total := Finset.sum_nonneg fun i _ => lpNorm_nonneg p (f i)
    linarith only [hpair 1,hpair 2,hpair 3,hn]
  have hfac (i : Fin 4) : sharpWeightFactor 1 i=1 := by norm_num [sharpWeightFactor]
  have hscale (i : Fin 4) : weightedScale 1 i=1 := by simp [weightedScale,hfac]
  have hrows : weightedRows p 1 f=total := by simp [weightedRows,hfac,total]
  have hfreq (i : Fin 4) : weightedFrequency p 1 f i=lpNorm p (f i)/total := by
    simp [weightedFrequency,hfac,hrows]
  have hmass : weightedMass p q 1 f=1 := by
    simp only [weightedMass,hfreq,hscale,Real.one_rpow,mul_one,← Finset.sum_div]
    change total/total=1
    exact div_self htotal.ne'
  let w := transformedWeights p q 1 f
  have hw' (i : Fin 4) : w i=lpNorm p (f i)/total := by
    simp [w,transformedWeights,hfreq,hscale,hmass]
  have hwHalf (i : Fin 4) : w i≤1/2 := by
    rw [hw',div_le_iff₀ htotal]
    have h := row_norm_at_most_half hpq.lt.le f hvec i
    change 2*lpNorm p (f i)≤total at h
    linarith only [h]
  have hrowsPos := hrows.symm ▸ htotal
  obtain ⟨hw,hWSum⟩ := transformedWeights_probability (q:=q) (by norm_num : (1:ℝ)≤1) f hrowsPos
  have hb := hbudget w hw hWSum hwHalf
  have hb' : ScalarBudget q w (1/weightedMass p q 1 f) := by simpa [hmass] using hb
  simpa only [one_mul,hrows,total] using
    sharp_pairs_of_transformed_budget hpq (by norm_num : (1:ℝ)≤1) f hz hrowsPos hb'

theorem ordinary_hlawka_of_scalar_budgets {ι : Type*} [Fintype ι] {p q : ℝ}
    (hpq : p.HolderConjugate q)
    (hbudget : ∀ w : Fin 4 → ℝ, (∀ i,0≤w i) → (∑ i,w i)=1 →
      (∀ i,w i≤1/2) → ScalarBudget q w 1)
    (x y z : ι → ℝ) :
    0≤hlawkaDeficit p 1 x y z := by
  let f : Fin 4 → ι → ℝ := ![-(x+y+z),x,y,z]
  have f0 : f 0=-(x+y+z) := rfl
  have f1 : f 1=x := rfl
  have f2 : f 2=y := rfl
  have f3 : f 3=z := rfl
  have hz (j : ι) : f 0 j+f 1 j+f 2 j+f 3 j=0 := by
    rw [f0,f1,f2,f3]
    simp only [Pi.neg_apply,Pi.add_apply]
    ring
  have h := ordinary_pairs_of_scalar_budgets hpq hbudget f hz
  have hP1 : f 0+f 1=-(y+z) := by rw [f0,f1]; abel
  have hP2 : f 0+f 2=-(x+z) := by rw [f0,f2]; abel
  have hP3 : f 0+f 3=-(x+y) := by rw [f0,f3]; abel
  rw [hP1,hP2,hP3] at h
  simp only [lpNorm_neg,Fin.sum_univ_four,f0,f1,f2,f3] at h
  rw [hlawkaDeficit_eq]
  simp only [one_mul,pairGapSum,pairGap,tripleGap]
  linarith only [h]


end HlawkaSchatten.Threshold
end

section
open MeasureTheory Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

noncomputable def laplacePowerKernel (β s t : ℝ) : ℝ :=
  (1-Real.exp (-(s*t)))*t^(-β-1)

noncomputable def laplacePowerMass (β : ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), laplacePowerKernel β 1 t

theorem laplaceKernel_bounds {s t : ℝ} (hs : 0≤s) (ht : 0≤t) :
    0≤1-Real.exp (-(s*t)) ∧ 1-Real.exp (-(s*t))≤s*t ∧ 1-Real.exp (-(s*t))≤1 := by
  have hn := mul_nonneg hs ht
  have he := Real.add_one_le_exp (-(s*t))
  have hp := Real.exp_pos (-(s*t))
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hn)),
    by linarith only [he],by linarith only [hp]⟩

theorem laplacePowerKernel_nonneg {β s t : ℝ} (hs : 0≤s) (ht : 0≤t) :
    0≤laplacePowerKernel β s t :=
  mul_nonneg (laplaceKernel_bounds hs ht).1 (Real.rpow_nonneg ht _)

theorem laplacePowerKernel_le_exp {β s t : ℝ} (hs : 0≤s) (ht : 0≤t) :
    laplacePowerKernel β s t≤2*Real.exp s*laplacePowerKernel β 1 t := by
  have hExp := Real.add_one_le_exp t
  have ht1 : 0<1+t := by linarith only [ht]
  have hInverse : Real.exp (-t)≤(1+t)⁻¹ := by
    rw [Real.exp_neg,inv_le_inv₀ (Real.exp_pos _) ht1]
    linarith only [hExp]
  have hFraction : t/(1+t) ≤ 1-Real.exp (-t) := by
    have E : t/(1+t)=1-(1+t)⁻¹ := by field_simp <;> ring
    rw [E]
    linarith only [hInverse]
  have hmin : min t 1≤2*(t/(1+t)) := by
    rcases le_total t 1 with h | h
    · rw [min_eq_left h,← mul_div_assoc,le_div_iff₀ ht1]
      have H := mul_le_mul_of_nonneg_right h ht
      nlinarith only [H]
    · rw [min_eq_right h,← mul_div_assoc,le_div_iff₀ ht1]
      linarith only [h]
  have H := laplaceKernel_bounds hs ht
  have hfirst : 1-Real.exp (-(s*t))≤Real.exp s*min t 1 := by
    rcases le_total t 1 with h | h
    · rw [min_eq_left h]
      have he := Real.add_one_le_exp s
      exact H.2.1.trans (mul_le_mul_of_nonneg_right (by linarith only [he]) ht)
    · rw [min_eq_right h,mul_one]
      exact H.2.2.trans (Real.one_le_exp_iff.mpr hs)
  have hl := hfirst.trans (mul_le_mul_of_nonneg_left
    (hmin.trans (mul_le_mul_of_nonneg_left hFraction (by positivity))) (Real.exp_pos s).le)
  unfold laplacePowerKernel
  rw [one_mul]
  have hd := mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg ht (-β-1))
  simpa only [mul_left_comm,mul_assoc] using hd

theorem laplacePowerKernel_integrable {β s : ℝ} (hβ : 0<β) (hβ₁ : β<1) (hs : 0≤s) :
    IntegrableOn (laplacePowerKernel β s) (Ioi 0) := by
  have hmeas : Measurable (laplacePowerKernel β s) := by unfold laplacePowerKernel; fun_prop
  have hsmall : IntegrableOn (fun t : ℝ => t^(-β)) (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith only [hβ₁])
  have hlarge : IntegrableOn (fun t : ℝ => t^(-β-1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith only [hβ]) zero_lt_one
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 from zero_le_one)]
  apply IntegrableOn.union
  · apply (hsmall.const_mul s).mono' hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have H := laplaceKernel_bounds hs ht.1.le
    have htp := Real.rpow_nonneg ht.1.le (-β-1)
    rw [Real.norm_eq_abs,laplacePowerKernel,abs_of_nonneg (mul_nonneg H.1 htp)]
    calc
      _ ≤ (s*t)*t^(-β-1) := mul_le_mul_of_nonneg_right H.2.1 htp
      _ = s*t^(-β) := by rw [mul_assoc,mul_comm t,← Real.rpow_add_one ht.1.ne',sub_add_cancel]
  · apply hlarge.mono' hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0<t := zero_lt_one.trans ht
    have H := laplaceKernel_bounds hs ht'.le
    have htp := Real.rpow_nonneg ht'.le (-β-1)
    rw [Real.norm_eq_abs,laplacePowerKernel,abs_of_nonneg (mul_nonneg H.1 htp)]
    exact (mul_le_mul_of_nonneg_right H.2.2 htp).trans_eq (one_mul _)

theorem laplacePowerMass_pos {β : ℝ} (hβ : 0<β) (hβ₁ : β<1) :
    0<laplacePowerMass β := by
  unfold laplacePowerMass
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ (laplacePowerKernel_integrable hβ hβ₁ zero_le_one)]
  · have hsupport : Function.support (laplacePowerKernel β 1) ∩ Ioi 0=Ioi 0 := by
      apply inter_eq_right.mpr
      intro t ht
      have ht' : 0<t := ht
      have H : 0<1-Real.exp (-(1*t)) := by
        apply sub_pos.mpr
        rw [Real.exp_lt_one_iff,one_mul]
        exact neg_neg_of_pos ht'
      exact (mul_pos H (Real.rpow_pos_of_pos ht' _)).ne'
    rw [hsupport,Real.volume_Ioi]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (laplaceKernel_bounds zero_le_one ht.le).1 (Real.rpow_nonneg ht.le _)

theorem integral_laplacePowerKernel {β s : ℝ} (hβ : 0<β) (hs : 0≤s) :
    (∫ t in Ioi (0:ℝ), laplacePowerKernel β s t)=s^β*laplacePowerMass β := by
  rcases hs.eq_or_lt with hzero | hpos
  · simp [← hzero,laplacePowerKernel,Real.zero_rpow hβ.ne']
  have hterm (t : ℝ) (ht : t∈Ioi (0:ℝ)) :
      laplacePowerKernel β s t=s^(β+1)*laplacePowerKernel β 1 (s*t) := by
    have ht' : 0<t := ht
    have hpow : s^(β+1)*s^(-β-1)=1 := by
      rw [← Real.rpow_add hpos,show β+1+(-β-1)=0 by ring,Real.rpow_zero]
    simp only [laplacePowerKernel,one_mul,Real.mul_rpow hpos.le ht'.le]
    linear_combination -(1-Real.exp (-(s*t)))*t^(-β-1)*hpow
  calc
    _ = ∫ t in Ioi (0:ℝ), s^(β+1)*laplacePowerKernel β 1 (s*t) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hterm t ht
    _ = s^(β+1)*(s⁻¹*laplacePowerMass β) := by
      rw [integral_const_mul,integral_comp_mul_left_Ioi _ _ hpos]
      simp [laplacePowerMass]
    _ = _ := by rw [Real.rpow_add_one hpos.ne',mul_assoc,← mul_assoc s,
        mul_inv_cancel₀ hpos.ne',one_mul]


end HlawkaSchatten.Threshold
end

section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem poisson_laplace_terms (r : ℝ≥0) (t : ℝ) (n : ℕ) :
    Real.exp (- (r:ℝ)) * (r:ℝ)^n / n.factorial * Real.exp (-(t*(n:ℝ))) =
      Real.exp (- (r:ℝ))*(((r:ℝ)*Real.exp (-t))^n/n.factorial) := by
  rw [mul_pow,← Real.exp_nat_mul]
  rw [show (n:ℝ)*(-t)= -(t*(n:ℝ)) by ring]
  ring

theorem integrable_poisson_laplace (r : ℝ≥0) (t : ℝ) :
    Integrable (fun n : ℕ => Real.exp (-(t*(n:ℝ)))) (poissonMeasure r) := by
  apply integrable_poissonMeasure_iff.mpr
  simp_rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),poisson_laplace_terms]
  exact (NormedSpace.expSeries_div_hasSum_exp ((r:ℝ)*Real.exp (-t))).summable.mul_left _

theorem integral_poisson_laplace (r : ℝ≥0) (t : ℝ) :
    (∫ n : ℕ, Real.exp (-(t*(n:ℝ))) ∂poissonMeasure r)=
      Real.exp ((r:ℝ)*(Real.exp (-t)-1)) := by
  rw [integral_poissonMeasure]
  simp_rw [smul_eq_mul,poisson_laplace_terms]
  rw [tsum_mul_left,(NormedSpace.expSeries_div_hasSum_exp ((r:ℝ)*Real.exp (-t))).tsum_eq,
    ← Real.exp_eq_exp_ℝ,← Real.exp_add]
  congr 1
  ring

noncomputable def poissonFamily {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) : Measure (ι → ℕ) :=
  Measure.pi fun i => poissonMeasure (r i)

instance poissonFamily_probability {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) :
    IsProbabilityMeasure (poissonFamily r) := by
  unfold poissonFamily
  infer_instance

private theorem poisson_family_product {ι : Type*} [Fintype ι] (a : ι → ℝ) (n : ι → ℕ) :
    Real.exp (-(∑ i,a i*(n i:ℝ)))=∏ i,Real.exp (-(a i*(n i:ℝ))) := by
  rw [← Finset.sum_neg_distrib,Real.exp_sum]

theorem integrable_poisson_family_laplace {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) (a : ι → ℝ) :
    Integrable (fun n : ι → ℕ => Real.exp (-(∑ i,a i*(n i:ℝ)))) (poissonFamily r) := by
  simp_rw [poissonFamily,poisson_family_product]
  exact Integrable.fintype_prod fun i => integrable_poisson_laplace (r i) (a i)

theorem integral_poisson_family_laplace {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) (a : ι → ℝ) :
    (∫ n : ι → ℕ, Real.exp (-(∑ i,a i*(n i:ℝ))) ∂poissonFamily r)=
      Real.exp (∑ i,(r i:ℝ)*(Real.exp (-(a i))-1)) := by
  calc
    _ = ∫ n : ι → ℕ, (∏ i,Real.exp (-(a i*(n i:ℝ)))) ∂poissonFamily r := by
      simp_rw [poisson_family_product]
    _ = ∏ i, ∫ n : ℕ, Real.exp (-(a i*(n:ℝ))) ∂poissonMeasure (r i) := by
      exact integral_fintype_prod_eq_prod (fun i (n : ℕ) => Real.exp (-(a i*(n:ℝ))))
    _ = _ := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ => integral_poisson_laplace (r i) (a i)


end HlawkaSchatten.Threshold
end

section
open MeasureTheory Set
open scoped NNReal BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

noncomputable def poissonSum {ι : Type*} [Fintype ι] (a : ι → ℝ) (n : ι → ℕ) : ℝ :=
  ∑ i,a i*(n i:ℝ)

theorem poissonSum_nonneg {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i,0≤a i)
    (n : ι → ℕ) : 0≤poissonSum a n :=
  Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (Nat.cast_nonneg _)

theorem poissonSum_scale {ι : Type*} [Fintype ι] (a : ι → ℝ) (s : ℝ) (n : ι → ℕ) :
    poissonSum (fun i => s*a i) n=s*poissonSum a n := by
  simp only [poissonSum,mul_assoc,Finset.mul_sum]

private theorem integrable_exp_poisson_sum {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) (a : ι → ℝ) :
    Integrable (fun n => Real.exp (poissonSum a n)) (poissonFamily r) := by
  have h := integrable_poisson_family_laplace r (fun i => -a i)
  simp only [neg_mul,Finset.sum_neg_distrib,neg_neg] at h
  exact h

theorem integrable_poisson_sum_rpow {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) {a : ι → ℝ}
    {β : ℝ} (hβ : 0≤β) (hβ₁ : β≤1) (ha : ∀ i,0≤a i) :
    Integrable (fun n => (poissonSum a n)^β) (poissonFamily r) := by
  have hm : Measurable (fun n => (poissonSum a n)^β) := by unfold poissonSum; fun_prop
  apply (integrable_exp_poisson_sum r a).mono' hm.aestronglyMeasurable
  filter_upwards [] with n
  have h := poissonSum_nonneg ha n
  have hpow : (poissonSum a n)^β≤1+poissonSum a n := by
    rcases le_total (poissonSum a n) 1 with H | H
    · exact ((Real.rpow_le_rpow h H hβ).trans_eq (Real.one_rpow _)).trans (by linarith)
    · exact ((Real.rpow_le_rpow_of_exponent_le H hβ₁).trans_eq (Real.rpow_one _)).trans (by linarith)
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg h _)]
  exact hpow.trans (by linarith only [Real.add_one_le_exp (poissonSum a n)])

private theorem poisson_laplace_kernel_integrable {ι : Type*} [Fintype ι] (r : ι → ℝ≥0)
    {a : ι → ℝ} (ha : ∀ i,0≤a i) {β : ℝ} (hβ : 0<β) (hβ₁ : β<1) :
    Integrable (fun v : (ι → ℕ) × ℝ => laplacePowerKernel β (poissonSum a v.1) v.2)
      ((poissonFamily r).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hm : Measurable (fun v : (ι → ℕ) × ℝ => laplacePowerKernel β (poissonSum a v.1) v.2) := by
    unfold laplacePowerKernel poissonSum
    fun_prop
  have hprod := ((integrable_exp_poisson_sum r a).const_mul 2).mul_prod
    (laplacePowerKernel_integrable hβ hβ₁ zero_le_one)
  apply hprod.mono' hm.aestronglyMeasurable
  have ht : ∀ᵐ v : (ι → ℕ) × ℝ ∂((poissonFamily r).prod (volume.restrict (Ioi (0:ℝ)))), 0<v.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).mpr
    exact Filter.Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi
  filter_upwards [ht] with v hv
  have hpos := poissonSum_nonneg ha v.1
  rw [Real.norm_eq_abs,abs_of_nonneg (laplacePowerKernel_nonneg hpos hv.le)]
  exact laplacePowerKernel_le_exp hpos hv.le

theorem poisson_sum_rpow_representation {ι : Type*} [Fintype ι] (r : ι → ℝ≥0)
    {a : ι → ℝ} (ha : ∀ i,0≤a i) {β : ℝ} (hβ : 0<β) (hβ₁ : β<1) :
    (∫ n, (poissonSum a n)^β ∂poissonFamily r)*laplacePowerMass β =
      ∫ t in Ioi (0:ℝ), (1-Real.exp (-∑ i,(r i:ℝ)*(1-Real.exp (-(t*a i)))))*t^(-β-1) := by
  calc
    _ = ∫ n, (∫ t in Ioi (0:ℝ),laplacePowerKernel β (poissonSum a n) t) ∂poissonFamily r := by
      rw [← integral_mul_const]
      exact integral_congr_ae (Filter.Eventually.of_forall fun n =>
        (integral_laplacePowerKernel hβ (poissonSum_nonneg ha n)).symm)
    _ = ∫ t in Ioi (0:ℝ), (∫ n,laplacePowerKernel β (poissonSum a n) t ∂poissonFamily r) :=
      integral_integral_swap (poisson_laplace_kernel_integrable r ha hβ hβ₁)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with t
      have hLaplace := integrable_poisson_family_laplace r (fun i => t*a i)
      change Integrable (fun n => Real.exp (-(poissonSum (fun i => t*a i) n))) (poissonFamily r) at hLaplace
      simp only [poissonSum_scale] at hLaplace
      have hg := integral_poisson_family_laplace r (fun i => t*a i)
      change (∫ n,Real.exp (-(poissonSum (fun i => t*a i) n)) ∂poissonFamily r)=_ at hg
      simp only [poissonSum_scale] at hg
      have hSwap (n : ι → ℕ) : poissonSum a n*t=t*poissonSum a n := mul_comm _ _
      simp only [laplacePowerKernel,hSwap,integral_mul_const]
      rw [integral_sub (integrable_const _) hLaplace,hg,integral_const,probReal_univ,one_smul]
      have hsign : (∑ i,(r i:ℝ)*(Real.exp (-(t*a i))-1))=
          -(∑ i,(r i:ℝ)*(1-Real.exp (-(t*a i)))) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsign]


end HlawkaSchatten.Threshold
end

section
open MeasureTheory Set Filter
open scoped NNReal Topology BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

abbrev LaplaceGrid (n : ℕ) := Fin ((n+1)^2)

noncomputable def gridAbscissa (n : ℕ) (i : LaplaceGrid n) : ℝ :=
  ((i.val:ℝ)+1)/((n:ℝ)+1)

noncomputable def gridCell (n : ℕ) (i : LaplaceGrid n) : Set ℝ :=
  Ico (gridAbscissa n i) (((i.val:ℝ)+2)/((n:ℝ)+1))

theorem gridAbscissa_pos (n : ℕ) (i : LaplaceGrid n) : 0<gridAbscissa n i := by
  unfold gridAbscissa
  positivity

private theorem gridCell_subset_pos (n : ℕ) (i : LaplaceGrid n) : gridCell n i⊆Ioi 0 := by
  intro t ht
  exact (gridAbscissa_pos n i).trans_le ht.1

private theorem gridCell_unique {n : ℕ} {i j : LaplaceGrid n} {t : ℝ}
    (hi : t∈gridCell n i) (hj : t∈gridCell n j) : i=j := by
  have hsep {a b : LaplaceGrid n} (hab : a<b) (ha : t∈gridCell n a) (hb : t∈gridCell n b) : False := by
    have hi : a.val<b.val := hab
    have h : a.val+1≤b.val := by omega
    have h' : (a.val:ℝ)+1≤(b.val:ℝ) := by exact_mod_cast h
    have hcross : ((a.val:ℝ)+2)/((n:ℝ)+1)≤gridAbscissa n b := by
      exact div_le_div_of_nonneg_right (by linarith only [h']) (by positivity)
    exact (ha.2.trans_le (hcross.trans hb.1)).false
  rcases lt_trichotomy i j with h | rfl | h
  · exact (hsep h hi hj).elim
  · rfl
  · exact (hsep h hj hi).elim

private theorem gridCell_eventually {t : ℝ} (ht : 0<t) :
    ∀ᶠ n : ℕ in atTop, ∃ i : LaplaceGrid n, t∈gridCell n i := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [hN.eventually (eventually_gt_atTop (max t (1/t)))] with n hn
  let N : ℝ := (n:ℝ)+1
  have hN0 : 0<N := by dsimp [N]; positivity
  have htN : t<N := (le_max_left _ _).trans_lt hn
  have hTN : 1≤N*t := by
    have h := (div_lt_iff₀ ht).mp ((le_max_right _ _).trans_lt hn)
    exact h.le
  let k := ⌊N*t⌋₊
  have hk₁ : 1≤k := by exact Nat.le_floor (by exact_mod_cast hTN)
  have hkLo : (k:ℝ)≤N*t := Nat.floor_le (mul_nonneg hN0.le ht.le)
  have hkHi : N*t<(k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk₂ : k<(n+1)^2 := by
    have h : (k:ℝ)<((n:ℝ)+1)^2 := by
      have H := mul_lt_mul_of_pos_left htN hN0
      nlinarith only [hkLo,H,show N=(n:ℝ)+1 from rfl]
    exact_mod_cast h
  let i : LaplaceGrid n := ⟨k-1,by omega⟩
  have hi : i.val+1=k := by dsimp [i]; omega
  have hi' : (i.val:ℝ)+1=k := by exact_mod_cast hi
  refine ⟨i,?_⟩
  change ((i.val:ℝ)+1)/N≤t ∧ t<((i.val:ℝ)+2)/N
  rw [div_le_iff₀ hN0,lt_div_iff₀ hN0]
  rw [mul_comm t]
  constructor
  · linarith only [hi',hkLo]
  · linarith only [hi',hkHi]

noncomputable def gridIntegrand (α s : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i : LaplaceGrid n, (gridCell n i).indicator
    (fun t => (1-Real.exp (-(s*gridAbscissa n i)))*t^(-α-1)) t

private theorem gridIntegrand_on_cell {α s t : ℝ} {n : ℕ} {i : LaplaceGrid n}
    (ht : t∈gridCell n i) :
    gridIntegrand α s n t=(1-Real.exp (-(s*gridAbscissa n i)))*t^(-α-1) := by
  unfold gridIntegrand
  rw [Finset.sum_eq_single i,Set.indicator_of_mem ht]
  · intro j _ hji
    exact Set.indicator_of_notMem (fun hj => hji (gridCell_unique hj ht)) _
  · simp

private theorem gridIntegrand_nonneg_le {α s t : ℝ} (hs : 0≤s) (ht : 0<t) (n : ℕ) :
    0≤gridIntegrand α s n t ∧ gridIntegrand α s n t≤laplacePowerKernel α s t := by
  by_cases h : ∃ i : LaplaceGrid n, t∈gridCell n i
  · obtain ⟨i,hi⟩ := h
    rw [gridIntegrand_on_cell hi]
    have ha := gridAbscissa_pos n i
    refine ⟨mul_nonneg (laplaceKernel_bounds hs ha.le).1 (Real.rpow_nonneg ht.le _),?_⟩
    have H := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hi.1 hs))
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left H 1) (Real.rpow_nonneg ht.le _)
  · push Not at h
    simp only [gridIntegrand,Set.indicator_of_notMem (h _),Finset.sum_const_zero]
    exact ⟨le_rfl,laplacePowerKernel_nonneg hs ht.le⟩

private theorem gridIntegrand_tendsto {α s t : ℝ} (hs : 0≤s) (ht : 0<t) :
    Tendsto (fun n => gridIntegrand α s n t) atTop (𝓝 (laplacePowerKernel α s t)) := by
  let inner (n : ℕ) : ℝ := (1-Real.exp (-(s*(t-1/((n:ℝ)+1)))))*t^(-α-1)
  have hlower : Tendsto inner atTop (𝓝 (laplacePowerKernel α s t)) := by
    have H : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hT : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
    have hOne : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have J := Real.continuous_exp.continuousAt.tendsto.comp (((hT.sub H).const_mul s).neg)
    simpa [inner,laplacePowerKernel,Function.comp_def] using (hOne.sub J).mul_const (t^(-α-1))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds _
    (Filter.Eventually.of_forall fun n => (gridIntegrand_nonneg_le hs ht n).2)
  filter_upwards [gridCell_eventually ht] with n hn
  obtain ⟨i,hi⟩ := hn
  rw [gridIntegrand_on_cell hi]
  have hr : t<gridAbscissa n i+1/((n:ℝ)+1) := by
    unfold gridAbscissa
    rw [← add_div,show (i.val:ℝ)+1+1=(i.val:ℝ)+2 by ring]
    exact hi.2
  have H := Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (show t-1/((n:ℝ)+1)≤gridAbscissa n i by linarith only [hr]) hs))
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left H 1) (Real.rpow_nonneg ht.le _)

private theorem gridMoment_integrable {α : ℝ} (hα : 0<α) (n : ℕ) (i : LaplaceGrid n) :
    IntegrableOn (fun t : ℝ => t^(-α-1)) (gridCell n i) := by
  have hab := gridAbscissa_pos n i
  refine (integrableOn_Ioi_rpow_of_lt (by linarith only [hα]) (half_pos hab)).mono_set ?_
  intro t ht
  exact (half_lt_self hab).trans_le ht.1

noncomputable def gridRate (α : ℝ) (n : ℕ) (i : LaplaceGrid n) : ℝ≥0 :=
  Real.toNNReal ((∫ t in gridCell n i,t^(-α-1))/laplacePowerMass α)

noncomputable def gridBernstein (α s : ℝ) (n : ℕ) : ℝ :=
  ∑ i : LaplaceGrid n, (gridRate α n i:ℝ)*(1-Real.exp (-(s*gridAbscissa n i)))

theorem gridBernstein_nonneg {α s : ℝ} (hs : 0≤s) (n : ℕ) : 0≤gridBernstein α s n :=
  Finset.sum_nonneg fun i _ => mul_nonneg (NNReal.coe_nonneg _) (laplaceKernel_bounds hs (gridAbscissa_pos n i).le).1

private theorem integral_gridIntegrand {α s : ℝ} (hα : 0<α) (hα₁ : α<1) (n : ℕ) :
    (∫ t in Ioi (0:ℝ),gridIntegrand α s n t)=gridBernstein α s n*laplacePowerMass α := by
  have hm := laplacePowerMass_pos hα hα₁
  unfold gridIntegrand gridBernstein
  rw [integral_finsetSum,Finset.sum_mul]
  · apply Finset.sum_congr rfl
    intro i _
    have hsCell : MeasurableSet (gridCell n i) := measurableSet_Ico
    have sub := gridCell_subset_pos n i
    rw [integral_indicator hsCell,Measure.restrict_restrict hsCell,inter_eq_left.mpr sub,
      integral_const_mul]
    have hI : 0≤∫ t in gridCell n i,t^(-α-1) := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem hsCell] with t ht
      exact Real.rpow_nonneg (sub ht).le _
    rw [gridRate,Real.coe_toNNReal _ (div_nonneg hI hm.le)]
    field_simp [hm.ne']
  · intro i _
    exact ((integrable_indicator_iff measurableSet_Ico).mpr
      ((gridMoment_integrable hα n i).const_mul _)).restrict

theorem gridBernstein_le_rpow {α s : ℝ} (hα : 0<α) (hα₁ : α<1) (hs : 0≤s) (n : ℕ) :
    gridBernstein α s n≤s^α := by
  refine le_of_mul_le_mul_right ?_ (laplacePowerMass_pos hα hα₁)
  rw [← integral_gridIntegrand hα hα₁,← integral_laplacePowerKernel hα hs]
  have hterm (i : LaplaceGrid n) :
      Integrable ((gridCell n i).indicator (fun t : ℝ =>
        (1-Real.exp (-(s*gridAbscissa n i)))*t^(-α-1))) :=
    (integrable_indicator_iff measurableSet_Ico).mpr ((gridMoment_integrable hα n i).const_mul _)
  have hi : IntegrableOn (gridIntegrand α s n) (Ioi 0) := by
    have H := integrable_finsetSum Finset.univ (fun i _ => hterm i)
    exact H.restrict
  apply integral_mono_ae hi (laplacePowerKernel_integrable hα hα₁ hs)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (gridIntegrand_nonneg_le hs ht n).2

theorem gridBernstein_tendsto {α s : ℝ} (hα : 0<α) (hα₁ : α<1) (hs : 0≤s) :
    Tendsto (gridBernstein α s) atTop (𝓝 (s^α)) := by
  have meas (n : ℕ) : Measurable (gridIntegrand α s n) := by
    unfold gridIntegrand
    apply Finset.measurable_sum
    intro i _
    exact Measurable.indicator (by fun_prop) measurableSet_Ico
  have H := tendsto_integral_of_dominated_convergence (μ:=volume.restrict (Ioi (0:ℝ)))
    (F:=fun n => gridIntegrand α s n) (f:=laplacePowerKernel α s)
    (laplacePowerKernel α s) (fun n => (meas n).aestronglyMeasurable)
    (laplacePowerKernel_integrable hα hα₁ hs) (by
      intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have H := gridIntegrand_nonneg_le (α:=α) hs ht n
      simpa only [Real.norm_eq_abs,abs_of_nonneg H.1] using H.2) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact gridIntegrand_tendsto hs ht)
  simp_rw [integral_gridIntegrand hα hα₁,integral_laplacePowerKernel hα hs] at H
  have HT := H.div_const (laplacePowerMass α)
  simpa only [mul_div_cancel_right₀ _ (laplacePowerMass_pos hα hα₁).ne'] using HT


end HlawkaSchatten.Threshold
end

section
open MeasureTheory Set Filter
open scoped BigOperators Topology NNReal

namespace HlawkaSchatten.Threshold

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false

private theorem ordinary_Hlawka_iff {E : Type*} [Add E] (N : E → ℝ) :
    HasHlawkaConstant N 1 ↔ ∀ x y z,
      N (x+y)+N (x+z)+N (y+z)≤N x+N y+N z+N (x+y+z) := by
  unfold HasHlawkaConstant tripleGap pairGapSum pairGap
  constructor <;> intro h x y z <;> have H := h x y z <;> linarith only [H]

private noncomputable def subordinatedKernel (α β s t : ℝ) : ℝ :=
  (1-Real.exp (-(s*t^α)))*t^(-β-1)

private theorem subordinatedKernel_eq {α β s t : ℝ} (hα : 0<α) (ht : 0<t) :
    subordinatedKernel α β s t=t^(α-1)*laplacePowerKernel (β/α) s (t^α) := by
  have hp : α-1+α*(-(β/α)-1)=-β-1 := by field_simp; ring
  unfold subordinatedKernel laplacePowerKernel
  rw [mul_left_comm,← Real.rpow_mul ht.le,← Real.rpow_add ht,hp]

private theorem integrable_subordinatedKernel {α β s : ℝ} (hα : 0<α) (hβ : 0<β/α)
    (hβ₁ : β/α<1) (hs : 0≤s) : IntegrableOn (subordinatedKernel α β s) (Ioi 0) := by
  have hi := (integrableOn_Ioi_comp_rpow_iff' (laplacePowerKernel (β/α) s) hα.ne').mpr
    (laplacePowerKernel_integrable hβ hβ₁ hs)
  refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mp hi
  intro t ht
  exact (subordinatedKernel_eq hα ht).symm

private theorem integral_subordinatedKernel {α β s : ℝ} (hα : 0<α) (hβ : 0<β/α) (hs : 0≤s) :
    (∫ t in Ioi (0:ℝ),subordinatedKernel α β s t)=
      (laplacePowerMass (β/α)/α)*s^(β/α) := by
  have H := integral_comp_rpow_Ioi_of_pos (g:=laplacePowerKernel (β/α) s) hα
  have hI : α*(∫ t in Ioi (0:ℝ),subordinatedKernel α β s t)=s^(β/α)*laplacePowerMass (β/α) := by
    rw [← integral_const_mul,← integral_laplacePowerKernel hβ hs,← H]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [subordinatedKernel_eq hα ht,smul_eq_mul,mul_assoc]
  apply (mul_left_cancel₀ hα.ne')
  rw [hI]
  field_simp

private noncomputable def gridCoeff {ι : Type*} (p : ℝ) (n : ℕ) (x : ι → ℝ)
    (i : ι × LaplaceGrid n) : ℝ := gridAbscissa n i.2 * |x i.1|^p

private theorem gridCoeff_nonneg {ι : Type*} (p : ℝ) (n : ℕ) (x : ι → ℝ)
    (i : ι × LaplaceGrid n) : 0≤gridCoeff p n x i :=
  mul_nonneg (gridAbscissa_pos n i.2).le (Real.rpow_nonneg (abs_nonneg _) _)

private noncomputable def gridTwist {ι : Type*} (p : ℝ) (n : ℕ) (a : ι × LaplaceGrid n → ℕ)
    (x : ι → ℝ) (i : ι) : ℝ :=
  (∑ j : LaplaceGrid n, gridAbscissa n j*(a (i,j):ℝ))^(1/p)*x i

private theorem gridTwist_norm {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0<p)
    (n : ℕ) (a : ι × LaplaceGrid n → ℕ) (x : ι → ℝ) :
    lpNorm p (gridTwist p n a x)=(poissonSum (gridCoeff p n x) a)^(1/p) := by
  unfold DiagonalConstruction.lpNorm poissonSum
  rw [Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let u := ∑ j : LaplaceGrid n,gridAbscissa n j*(a (i,j):ℝ)
  have hu : 0≤u := Finset.sum_nonneg fun j _ =>
    mul_nonneg (gridAbscissa_pos n j).le (Nat.cast_nonneg _)
  change ‖u^(1/p)*x i‖^p = _
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg hu _),
    Real.mul_rpow (Real.rpow_nonneg hu _) (abs_nonneg _),← Real.rpow_mul hu,
    one_div_mul_cancel hp.ne',Real.rpow_one]
  simp only [u,gridCoeff,Finset.sum_mul,mul_right_comm]

private noncomputable def gridGauge {ι : Type*} [Fintype ι] (p α : ℝ) (n : ℕ) (x : ι → ℝ) : ℝ :=
  (∫ a : ι × LaplaceGrid n → ℕ,(poissonSum (gridCoeff p n x) a)^(1/p)
    ∂poissonFamily (fun i => gridRate α n i.2))*laplacePowerMass (1/p)

private theorem gridGauge_Hlawka {ι : Type*} [Fintype ι] {p α : ℝ} (hp : 1<p)
    (H : HasHlawkaConstant (lpNorm p : (ι → ℝ) → ℝ) 1) (n : ℕ) :
    HasHlawkaConstant (gridGauge p α n : (ι → ℝ) → ℝ) 1 := by
  apply (ordinary_Hlawka_iff _).mpr
  intro x y z
  let μ := poissonFamily (fun i : ι × LaplaceGrid n => gridRate α n i.2)
  let G (v : ι → ℝ) (a : ι × LaplaceGrid n → ℕ) := (poissonSum (gridCoeff p n v) a)^(1/p)
  have hg (v : ι → ℝ) : Integrable (G v) μ := by
    apply integrable_poisson_sum_rpow _ (by positivity) _ (gridCoeff_nonneg p n v)
    exact (div_le_one (zero_lt_one.trans hp)).mpr hp.le
  have hc : 0≤laplacePowerMass (1/p) :=
    (laplacePowerMass_pos (by positivity) ((div_lt_one (zero_lt_one.trans hp)).mpr hp)).le
  have hpoint (a : ι × LaplaceGrid n → ℕ) : G (x+y) a+G (x+z) a+G (y+z) a≤
      G x a+G y a+G z a+G (x+y+z) a := by
    simp only [G,← gridTwist_norm (zero_lt_one.trans hp)]
    have ht (u v : ι → ℝ) : gridTwist p n a (u+v)=gridTwist p n a u+gridTwist p n a v := by
      funext i
      simp only [gridTwist,Pi.add_apply,mul_add]
    simp only [ht]
    exact (ordinary_Hlawka_iff _).mp H _ _ _
  have Hi := integral_mono (((hg (x+y)).add (hg (x+z))).add (hg (y+z)))
    ((((hg x).add (hg y)).add (hg z)).add (hg (x+y+z))) hpoint
  rw [integral_add' ((hg (x+y)).add (hg (x+z))) (hg (y+z)),
    integral_add' (((hg x).add (hg y)).add (hg z)) (hg (x+y+z)),
    integral_add' (hg (x+y)) (hg (x+z)),integral_add' ((hg x).add (hg y)) (hg z),
    integral_add' (hg x) (hg y)] at Hi
  simpa only [add_mul,gridGauge] using mul_le_mul_of_nonneg_right Hi hc

private theorem gridGauge_integral {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1<p)
    (α : ℝ) (n : ℕ) (x : ι → ℝ) :
    gridGauge p α n x=
      ∫ t in Ioi (0:ℝ), (1-Real.exp (-(∑ i,gridBernstein α (t*|x i|^p) n)))*t^(-(1/p)-1) := by
  unfold gridGauge
  rw [poisson_sum_rpow_representation _ (gridCoeff_nonneg p n x) (by positivity)
    ((div_lt_one (zero_lt_one.trans hp)).mpr hp)]
  simp only [Fintype.sum_prod_type,gridBernstein,gridCoeff,← mul_assoc,mul_right_comm]

private theorem gridGauge_converges {ι : Type*} [Fintype ι] {p r : ℝ}
    (hr : 1<r) (hrp : r<p) (x : ι → ℝ) :
    Tendsto (fun n => gridGauge p (r/p) n x) atTop
      (𝓝 ((laplacePowerMass (1/r)/(r/p))*lpNorm r x)) := by
  have hP : 1<p := hr.trans hrp
  have hp : 0<p := zero_lt_one.trans hP
  have hr₀ : 0<r := zero_lt_one.trans hr
  let α := r/p
  let β := 1/p
  have hα : 0<α := div_pos hr₀ hp
  have hα₁ : α<1 := (div_lt_one hp).mpr hrp
  have hratio : β/α=1/r := by dsimp [α,β]; field_simp
  have hβ : 0<β/α := by rw [hratio]; positivity
  have hβ₁ : β/α<1 := by rw [hratio]; exact (div_lt_one hr₀).mpr hr
  let s := ∑ i,|x i|^r
  have hs : 0≤s := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  let B (n : ℕ) (t : ℝ) := ∑ i,gridBernstein α (t*|x i|^p) n
  let K (n : ℕ) (t : ℝ) := (1-Real.exp (-B n t))*t^(-β-1)
  have ht_power (t : ℝ) (ht : 0≤t) : (∑ i,(t*|x i|^p)^α)=s*t^α := by
    have hf (i : ι) : (t*|x i|^p)^α=|x i|^r*t^α := by
      rw [Real.mul_rpow ht (Real.rpow_nonneg (abs_nonneg _) _),← Real.rpow_mul (abs_nonneg _),
        show p*α=r by dsimp [α]; field_simp,mul_comm]
    simp only [hf,s,Finset.sum_mul]
  have hsum (t : ℝ) (ht : 0<t) : Tendsto (fun n => B n t) atTop (𝓝 (s*t^α)) := by
    rw [← ht_power t ht.le]
    exact tendsto_finsetSum _ fun i _ => gridBernstein_tendsto hα hα₁
      (mul_nonneg ht.le (Real.rpow_nonneg (abs_nonneg _) _))
  have hbounds (n : ℕ) (t : ℝ) (ht : 0<t) : 0≤B n t ∧ B n t≤s*t^α := by
    constructor
    · exact Finset.sum_nonneg fun i _ => gridBernstein_nonneg (mul_nonneg ht.le (Real.rpow_nonneg (abs_nonneg _) _)) n
    · rw [← ht_power t ht.le]
      exact Finset.sum_le_sum fun i _ => gridBernstein_le_rpow hα hα₁
        (mul_nonneg ht.le (Real.rpow_nonneg (abs_nonneg _) _)) n
  have hmeas (n : ℕ) : Measurable (K n) := by unfold K B gridBernstein; fun_prop
  have H := tendsto_integral_of_dominated_convergence (μ:=volume.restrict (Ioi (0:ℝ)))
    (F:=K) (f:=subordinatedKernel α β s) (subordinatedKernel α β s)
    (fun n => (hmeas n).aestronglyMeasurable) (integrable_subordinatedKernel hα hβ hβ₁ hs)
    (by
      intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      obtain ⟨h₁,h₂⟩ := hbounds n t ht
      have hpos := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h₁))
      unfold K subordinatedKernel
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hpos (Real.rpow_nonneg ht.le _))]
      exact mul_le_mul_of_nonneg_right
        (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg h₂)) 1) (Real.rpow_nonneg ht.le _))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hOne : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have hExp := Real.continuous_exp.continuousAt.tendsto.comp (hsum t ht).neg
      exact (hOne.sub hExp).mul_const (t^(-β-1)))
  have hlim : (∫ t in Ioi (0:ℝ),subordinatedKernel α β s t)=
      (laplacePowerMass (1/r)/(r/p))*lpNorm r x := by
    rw [integral_subordinatedKernel hα hβ hs,hratio]
    simp only [α,s,DiagonalConstruction.lpNorm,Real.norm_eq_abs]
  rw [← hlim]
  exact H.congr fun n => (gridGauge_integral hP α n x).symm

/-- A higher real coordinate exponent transfers ordinary Hlawka to all smaller exponents above one. -/
theorem lp_Hlawka_of_ge {ι : Type*} [Fintype ι] {p r : ℝ} (hr : 1<r) (hrp : r≤p)
    (H : HasHlawkaConstant (lpNorm p : (ι → ℝ) → ℝ) 1) :
    HasHlawkaConstant (lpNorm r : (ι → ℝ) → ℝ) 1 := by
  rcases hrp.eq_or_lt with rfl | h
  · exact H
  have hp := hr.trans h
  let c := laplacePowerMass (1/r)/(r/p)
  have hc : 0<c := div_pos (laplacePowerMass_pos (by positivity)
    ((div_lt_one (zero_lt_one.trans hr)).mpr hr)) (by positivity)
  apply (ordinary_Hlawka_iff _).mpr
  intro x y z
  have hv (v : ι → ℝ) := gridGauge_converges hr h v
  have hL := ((hv (x+y)).add (hv (x+z))).add (hv (y+z))
  have hR := (((hv x).add (hv y)).add (hv z)).add (hv (x+y+z))
  have hI := le_of_tendsto_of_tendsto' hL hR fun n =>
    (ordinary_Hlawka_iff _).mp (gridGauge_Hlawka hp H n) x y z
  refine le_of_mul_le_mul_left ?_ hc
  simpa only [mul_add,c] using hI


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem vec3_two {A : Type*} (a b c : A) : (![a,b,c] : Fin 3 → A) 2=c := rfl
private theorem vec4_two {A : Type*} (a b c d : A) : (![a,b,c,d] : Fin 4 → A) 2=c := rfl
private theorem vec4_three {A : Type*} (a b c d : A) : (![a,b,c,d] : Fin 4 → A) 3=d := rfl

theorem zero_first_weight_budget {q : ℝ} {w : Fin 4 → ℝ}
    (hw : ∀ i,0≤w i) (hs : ∑ i,w i=1) (h0 : w 0=0) : ScalarBudget q w 1 := by
  let a : Fin 3 → ℝ := ![w 1,w 2,w 3]
  refine ⟨a,?_,?_,?_⟩
  · intro j
    fin_cases j <;> exact hw _
  · rw [Fin.sum_univ_four,h0,zero_add] at hs
    rw [Fin.sum_univ_three]
    exact hs.le
  · intro x
    refine ⟨-(x 0+x 1+x 2),?_⟩
    have h1 : ((x 0-x 1-x 2)- -(x 0+x 1+x 2))/2=x 0 := by ring
    have h2 : ((-x 0+x 1-x 2)- -(x 0+x 1+x 2))/2=x 1 := by ring
    have h3 : ((-x 0-x 1+x 2)- -(x 0+x 1+x 2))/2=x 2 := by ring
    simp only [Fin.sum_univ_four,Fin.sum_univ_three,signCenters,a,Matrix.cons_val_zero,
      Matrix.cons_val_one,vec3_two,vec4_two,vec4_three,
      h0,zero_mul,zero_add,h1,h2,h3]
    exact le_rfl

private def walshSwap (i : Fin 4) : Fin 4 → Fin 4 :=
  ![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]] i

def walshEquiv (i : Fin 4) : Fin 4 ≃ Fin 4 where
  toFun := walshSwap i
  invFun := walshSwap i
  left_inv j := by fin_cases i <;> fin_cases j <;> rfl
  right_inv j := by fin_cases i <;> fin_cases j <;> rfl

private def walshRay (i : Fin 4) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x,![x 0,-x 1,-x 2],![-x 0,x 1,-x 2],![-x 0,-x 1,x 2]] i

private theorem walsh_center (i j : Fin 4) (x : Fin 3 → ℝ) :
    signCenters (walshRay i x 0) (walshRay i x 1) (walshRay i x 2) j=
      signCenters (x 0) (x 1) (x 2) (walshEquiv i j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [walshRay,walshEquiv,walshSwap,signCenters,Matrix.vecHead,Matrix.vecTail,
      vec3_two,vec4_two,vec4_three] <;> ring

private theorem walsh_moment (q : ℝ) (i : Fin 4) (j : Fin 3) (x : Fin 3 → ℝ) :
    moment q (walshRay i x j)=moment q (x j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [walshRay,Matrix.vecHead,Matrix.vecTail,moment_even,vec3_two] <;> rfl

theorem walsh_equiv_zero (i : Fin 4) : walshEquiv i 0=i := by
  fin_cases i <;> rfl

theorem scalarBudget_walsh {q k : ℝ} {w : Fin 4 → ℝ} (i : Fin 4)
    (h : ScalarBudget q (w ∘ walshEquiv i) k) : ScalarBudget q w k := by
  obtain ⟨a,ha,hcap,h⟩ := h
  refine ⟨a,ha,hcap,?_⟩
  intro x
  obtain ⟨t,ht⟩ := h (walshRay i x)
  refine ⟨t,?_⟩
  simp only [Function.comp_apply,walsh_center,walsh_moment] at ht
  have hsum := (walshEquiv i).sum_comp fun j =>
    w j*moment q ((signCenters (x 0) (x 1) (x 2) j-t)/2)
  rwa [hsum] at ht

theorem scalarBudget_at_boundary {q : ℝ} (hq : 1≤q) {w : Fin 4 → ℝ}
    (hw : ∀ i,0≤w i) (hs : ∑ i,w i=1) {i : Fin 4}
    (hi : w i=0 ∨ w i=1/2) : ScalarBudget q w 1 := by
  apply scalarBudget_walsh i
  have hs' : (∑ j,(w ∘ walshEquiv i) j)=1 := ((walshEquiv i).sum_comp w).trans hs
  have hw' : ∀ j,0≤(w ∘ walshEquiv i) j := fun j => hw _
  have hzero : (w ∘ walshEquiv i) 0=w i := congrArg w (walsh_equiv_zero i)
  rcases hi with h | h
  · exact zero_first_weight_budget hw' hs' (hzero.trans h)
  · exact half_weight_budget hq hw' hs' (hzero.trans h)

private theorem abs_sq_as_moment (q x : ℝ) : ((x^2)^(q/2))=moment q x := by
  rw [← sq_abs,← Real.rpow_natCast,← Real.rpow_mul (abs_nonneg x)]
  congr 1
  push_cast
  ring

theorem scalar_clarkson_upper {q : ℝ} (hq : 0≤q) (hq₂ : q≤2) (x y : ℝ) :
    moment q (x+y)+moment q (x-y)≤2*(moment q x+moment q y) := by
  have h₀ : 0≤q/2 := div_nonneg hq (by norm_num)
  have h₁ : q/2≤1 := by linarith only [hq₂]
  have hm := (Real.concaveOn_rpow h₀ h₁).2 (x:=(x+y)^2) (y:=(x-y)^2)
    (show (x+y)^2∈Ici (0:ℝ) by rw [mem_Ici]; exact sq_nonneg _)
    (show (x-y)^2∈Ici (0:ℝ) by rw [mem_Ici]; exact sq_nonneg _)
    (show (0:ℝ)≤1/2 by norm_num)
    (show (0:ℝ)≤1/2 by norm_num) (show (1:ℝ)/2+1/2=1 by norm_num)
  simp only [smul_eq_mul,abs_sq_as_moment] at hm
  have hmid : (1/2)*(x+y)^2+(1/2)*(x-y)^2=x^2+y^2 := by ring
  rw [hmid] at hm
  have hs := Real.rpow_add_le_add_rpow (sq_nonneg x) (sq_nonneg y) h₀ h₁
  rw [abs_sq_as_moment,abs_sq_as_moment] at hs
  linarith only [hm,hs]

theorem scalarBudget_uniform {q : ℝ} (hq : 0≤q) (hq₂ : q≤2)
    (hc : 3*(1/2:ℝ)^q≤1) : ScalarBudget q (fun _ => 1/4) 1 := by
  let C := (1/2:ℝ)^q
  refine ⟨fun _ => C,fun _ => Real.rpow_nonneg (by norm_num) _,?_,?_⟩
  · rw [Fin.sum_univ_three]
    linarith only [hc]
  · intro x
    refine ⟨0,?_⟩
    let a := x 0
    let b := x 1
    let c := x 2
    have hp (s : ℝ) : moment q (s/2)=C*moment q s := by
      dsimp [C,moment]
      rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
        show |s|/2=(1/2)*|s| by ring,Real.mul_rpow (by norm_num) (abs_nonneg s)]
    have h1 := scalar_clarkson_upper hq hq₂ (a+b) c
    have h2 := scalar_clarkson_upper hq hq₂ (a-b) c
    have h3 := scalar_clarkson_upper hq hq₂ a b
    have hM : moment q (a+b+c)+moment q (a-b-c)+
        moment q (-a+b-c)+moment q (-a-b+c)≤
          4*(moment q a+moment q b+moment q c) := by
      rw [show -a+b-c= -(a-b+c) by ring,show -a-b+c= -(a+b-c) by ring,
        moment_even,moment_even]
      linarith only [h1,h2,h3]
    have H := mul_le_mul_of_nonneg_left hM (Real.rpow_nonneg (by norm_num : (0:ℝ)≤1/2) q)
    rw [Fin.sum_univ_four,Fin.sum_univ_three]
    simp only [signCenters,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_three,sub_zero,hp]
    change (1/4)*(C*moment q (a+b+c))+(1/4)*(C*moment q (a-b-c))+
      (1/4)*(C*moment q (-a+b-c))+(1/4)*(C*moment q (-a-b+c))≤_
    linarith only [H]


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private def permuteRows (e : Fin 3 ≃ Fin 3) : Fin 4 ≃ Fin 4 where
  toFun := Fin.cases 0 (fun i => (e i).succ)
  invFun := Fin.cases 0 (fun i => (e.symm i).succ)
  left_inv := fun i => Fin.cases rfl (fun j => by simp) i
  right_inv := fun i => Fin.cases rfl (fun j => by simp) i

private theorem permuteRows_zero (e : Fin 3 ≃ Fin 3) : permuteRows e 0=0 := rfl

private theorem permuteRows_succ (e : Fin 3 ≃ Fin 3) (j : Fin 3) :
    permuteRows e j.succ=(e j).succ := by simp [permuteRows]

private theorem row_center_zero (x : Fin 3 → ℝ) :
    signCenters (x 0) (x 1) (x 2) 0=∑ j,x j := by rw [Fin.sum_univ_three]; rfl

private theorem row_center_succ (x : Fin 3 → ℝ) (j : Fin 3) :
    signCenters (x 0) (x 1) (x 2) j.succ=2*x j-∑ k,x k := by
  rw [Fin.sum_univ_three]
  fin_cases j
  · change x 0-x 1-x 2=2*x 0-(x 0+x 1+x 2)
    ring
  · change -x 0+x 1-x 2=2*x 1-(x 0+x 1+x 2)
    ring
  · change -x 0-x 1+x 2=2*x 2-(x 0+x 1+x 2)
    ring

private theorem permute_center (e : Fin 3 ≃ Fin 3) (x : Fin 3 → ℝ) (i : Fin 4) :
    signCenters ((x ∘ e) 0) ((x ∘ e) 1) ((x ∘ e) 2) i=
      signCenters (x 0) (x 1) (x 2) (permuteRows e i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [permuteRows_zero,row_center_zero,row_center_zero]
    exact e.sum_comp x
  · rw [permuteRows_succ,row_center_succ,row_center_succ]
    rw [show (∑ k,(x ∘ e) k)=∑ k,x k from e.sum_comp x]
    rfl

private theorem scalarBudget_permute {q k : ℝ} {w : Fin 4 → ℝ} (e : Fin 3 ≃ Fin 3)
    (H : ScalarBudget q (w ∘ permuteRows e) k) : ScalarBudget q w k := by
  obtain ⟨a,ha,hs,H⟩ := H
  refine ⟨a ∘ e.symm,fun j => ha _,?_,?_⟩
  · exact (e.symm.sum_comp a).trans_le hs
  · intro x
    obtain ⟨h,hH⟩ := H (x ∘ e)
    refine ⟨h,?_⟩
    simp_rw [permute_center] at hH
    have hleft := (permuteRows e).sum_comp fun j =>
      w j*moment q ((signCenters (x 0) (x 1) (x 2) j-h)/2)
    have hright := e.sum_comp fun j => a (e.symm j)*moment q (x j)
    simp only [Function.comp_apply,Equiv.symm_apply_apply] at hH hright ⊢
    rwa [hleft,hright] at hH

private theorem sort_three (v : Fin 3 → ℝ) :
    ∃ e : Fin 3 ≃ Fin 3, v (e 2)≤v (e 1) ∧ v (e 1)≤v (e 0) := by
  have horder (u : Fin 3 ≃ Fin 3) (h : v (u 1)≤v (u 0)) :
      ∃ e : Fin 3 ≃ Fin 3, v (e 2)≤v (e 1) ∧ v (e 1)≤v (e 0) := by
    rcases le_or_gt (v (u 2)) (v (u 1)) with h21 | h21
    · exact ⟨u,h21,h⟩
    rcases le_or_gt (v (u 2)) (v (u 0)) with h20 | h20
    · refine ⟨(Equiv.swap 1 2).trans u,?_⟩
      change v (u 1)≤v (u 2) ∧ v (u 2)≤v (u 0)
      exact ⟨h21.le,h20⟩
    · refine ⟨((Equiv.swap 0 2).trans (Equiv.swap 0 1)).trans u,?_⟩
      change v (u 1)≤v (u 0) ∧ v (u 0)≤v (u 2)
      exact ⟨h,h20.le⟩
  rcases le_total (v 1) (v 0) with h | h
  · exact horder (Equiv.refl _) h
  · exact horder (Equiv.swap 0 1) h

/-- Every probability weight vector can be sorted by operations preserving the scalar budget. -/
theorem scalarBudget_of_sorted {q k : ℝ}
    (hsorted : ∀ w : Fin 4 → ℝ, (∀ i,0≤w i) → (∑ i,w i)=1 → (∀ i,w i≤1/2) →
      w 3≤w 2 → w 2≤w 1 → w 1≤w 0 → ScalarBudget q w k)
    (w : Fin 4 → ℝ) (hw : ∀ i,0≤w i) (hs : (∑ i,w i)=1) (hb : ∀ i,w i≤1/2) :
    ScalarBudget q w k := by
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  let W := w ∘ walshEquiv i
  have hW : ∀ j,W j≤W 0 := by
    intro j
    change w (walshEquiv i j)≤w (walshEquiv i 0)
    rw [walsh_equiv_zero]
    exact hmax _ (Finset.mem_univ _)
  obtain ⟨e,he₁,he₂⟩ := sort_three (fun j => W j.succ)
  let V := W ∘ permuteRows e
  have hsum : (∑ j,V j)=1 :=
    ((permuteRows e).sum_comp W).trans (((walshEquiv i).sum_comp w).trans hs)
  apply scalarBudget_walsh i
  apply scalarBudget_permute e
  refine hsorted V (fun j => hw _) hsum (fun j => hb _) ?_ ?_ ?_
  · change W (permuteRows e (2 : Fin 3).succ)≤W (permuteRows e (1 : Fin 3).succ)
    simpa only [permuteRows_succ] using he₁
  · change W (permuteRows e (1 : Fin 3).succ)≤W (permuteRows e (0 : Fin 3).succ)
    simpa only [permuteRows_succ] using he₂
  · change W (permuteRows e 1)≤W (permuteRows e 0)
    rw [permuteRows_zero]
    exact hW _


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false

noncomputable def criticalP : ℝ := Real.log 3/Real.log (3/2)
noncomputable def criticalQ : ℝ := Real.log 3/Real.log 2

private theorem criticalP_gt_one : 1<criticalP := by
  have h : 0<Real.log (3/2) := Real.log_pos (by norm_num)
  have H := Real.strictMonoOn_log (show (3/2:ℝ)∈Set.Ioi 0 by norm_num)
    (show (3:ℝ)∈Set.Ioi 0 by norm_num) (show (3/2:ℝ)<3 by norm_num)
  exact (lt_div_iff₀ h).mpr (by simpa using H)

theorem critical_holder_conjugate : criticalP.HolderConjugate criticalQ := by
  have hlog : Real.log (3/2)=Real.log 3-Real.log 2 := by rw [Real.log_div (by norm_num) (by norm_num)]
  have h2 := (Real.log_pos (show (1:ℝ)<2 by norm_num)).ne'
  have h3 := (Real.log_pos (show (1:ℝ)<3 by norm_num)).ne'
  have h32 := (Real.log_pos (show (1:ℝ)<3/2 by norm_num)).ne'
  have H := Real.HolderConjugate.conjExponent criticalP_gt_one
  have h : criticalP/(criticalP-1)=criticalQ := by
    have hn : criticalP-1≠0 := sub_ne_zero.mpr criticalP_gt_one.ne'
    rw [div_eq_iff hn]
    unfold criticalP criticalQ
    field_simp [h2,h3,h32]
    rw [hlog]
    ring
  simpa only [Real.conjExponent,h] using H

private theorem criticalQ_le_two : criticalQ≤2 := by
  have h2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have H := Real.log_le_log (show (0:ℝ)<3 by norm_num) (show (3:ℝ)≤4 by norm_num)
  have J := Real.log_pow (2:ℝ) 2
  norm_num at J
  exact (div_le_iff₀ h2).mpr (by linarith only [H,J])

private theorem criticalQ_uniform_scale : 3*(1/2:ℝ)^criticalQ=1 := by
  have h2 := (Real.log_pos (show (1:ℝ)<2 by norm_num)).ne'
  have H : (2:ℝ)^criticalQ=3 := by
    rw [Real.rpow_def_of_pos (show (0:ℝ)<2 by norm_num),criticalQ,
      show Real.log 2*(Real.log 3/Real.log 2)=Real.log 3 by field_simp [h2],
      Real.exp_log (show (0:ℝ)<3 by norm_num)]
  rw [one_div,Real.inv_rpow (by norm_num : (0:ℝ)≤2),H]
  norm_num

private theorem critical_budget_of_sorted_interior
    (budget : ∀ w : Fin 4 → ℝ, (∑ i,w i)=1 → 0<w 3 → w 3≤w 2 → w 2≤w 1 → w 1≤w 0 →
      1/4<w 0 → w 0<1/2 → ScalarBudget criticalQ w 1) :
    ∀ w : Fin 4 → ℝ, (∀ i,0≤w i) → (∑ i,w i)=1 → (∀ i,w i≤1/2) → ScalarBudget criticalQ w 1 := by
  apply scalarBudget_of_sorted
  intro w hw hs hb h₃ h₂ h₁
  have hq := critical_holder_conjugate.symm.lt
  by_cases hz : w 3=0
  · exact scalarBudget_at_boundary hq.le hw hs (Or.inl hz)
  by_cases hh : w 0=1/2
  · exact scalarBudget_at_boundary hq.le hw hs (Or.inr hh)
  have h₂₀ := h₂.trans h₁
  have h₃₀ := h₃.trans h₂₀
  have hs' := hs
  rw [Fin.sum_univ_four] at hs'
  have hW : 1/4≤w 0 := by linarith only [hs',h₁,h₂₀,h₃₀]
  rcases hW.eq_or_lt with hU | hU
  · have h₁' : w 1=1/4 := by linarith only [hs',h₁,h₂₀,h₃₀,hU]
    have h₂' : w 2=1/4 := by linarith only [hs',h₁,h₂₀,h₃₀,hU]
    have h₃' : w 3=1/4 := by linarith only [hs',h₁,h₂₀,h₃₀,hU]
    have he : w=(fun _ => 1/4) := by
      funext j
      fin_cases j
      · exact hU.symm
      · exact h₁'
      · exact h₂'
      · exact h₃'
    rw [he]
    exact scalarBudget_uniform (zero_lt_one.trans hq).le criticalQ_le_two criticalQ_uniform_scale.le
  · exact budget w hs (lt_of_le_of_ne (hw 3) (fun e => hz e.symm)) h₃ h₂ h₁ hU
      (lt_of_le_of_ne (hb 0) hh)

/-- Ordinary Hlawka on the entire lower interval follows from one endpoint scalar budget. -/
theorem lower_interval_of_sorted_endpoint_budgets
    (budget : ∀ w : Fin 4 → ℝ, (∑ i,w i)=1 → 0<w 3 → w 3≤w 2 → w 2≤w 1 → w 1≤w 0 →
      1/4<w 0 → w 0<1/2 → ScalarBudget criticalQ w 1) :
    ∀ p : ℝ, 2≤p → p≤Real.log 3/Real.log (3/2) → ∀ n : ℕ,
      HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) 1 := by
  intro p hp hpW n
  apply lp_Hlawka_of_ge (p:=criticalP) (by linarith only [hp]) hpW
  intro x y z
  have H := ordinary_hlawka_of_scalar_budgets critical_holder_conjugate
    (critical_budget_of_sorted_interior budget) x y z
  rw [hlawkaDeficit_eq] at H
  linarith only [H]


end HlawkaSchatten.Threshold
end

theorem solution :
    ∀ p : ℝ, 2≤p → p≤Real.log 3/Real.log (3/2) → ∀ n : ℕ,
      HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) 1 := by
  apply HlawkaSchatten.Threshold.lower_interval_of_sorted_endpoint_budgets
  intro w hsum hpos h3 h2 h1 hquarter hhalf
  have h := HlawkaSchatten.LpThreshold.sorted_critical_scalar_budget w hsum hpos h3 h2 h1 hquarter hhalf
  simpa only [HlawkaSchatten.Threshold.ScalarBudget, HlawkaSchatten.Threshold.criticalQ,
    HlawkaSchatten.Threshold.signCenters, HlawkaSchatten.Threshold.moment] using h

#print axioms HlawkaSchatten.Threshold.lp_Hlawka_of_ge
#print axioms HlawkaSchatten.Threshold.lower_interval_of_sorted_endpoint_budgets
#print axioms solution
