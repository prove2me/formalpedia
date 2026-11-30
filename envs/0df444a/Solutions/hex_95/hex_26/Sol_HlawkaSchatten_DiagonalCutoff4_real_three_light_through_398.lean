-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.real_three_light_through_398
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T15:19:55.557491+00:00
-- url     : https://prove2.me/submissions/d79779af-f8bd-4f32-b716-a2ed12de7d9a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_b3.hex_3a.Thm_HlawkaSchatten_DiagonalCutoff4_sharp_light_scalar_budget_through_398
import Theorems.hex_44.hex_43.Thm_HlawkaSchatten_DiagonalCutoff4_scalar_budget_zero_weight_two_bound
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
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
import Mathlib.Topology.Order.IntermediateValue

open scoped BigOperators NNReal Topology
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

/- Generic coordinate norm, cyclic, and rational power facts adapted from
accepted Prove2Me proofs by Ezzeri Esa, bwdaugherty and Yuxuan Xu (Apache-2.0). -/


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

namespace HlawkaSchatten.DiagonalConstruction
theorem cyclicA_pos {p t : ℝ} (ht : 0 ≤ t) : 0 < cyclicA p t := by
  unfold cyclicA
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The cyclic pair-sum norm is nonneg. -/
theorem cyclicB_nonneg (p t : ℝ) : 0 ≤ cyclicB p t := by
  unfold cyclicB
  positivity

/-- Raising `cyclicA` to the `p`-th power recovers `t^p + 2`. -/
theorem cyclicA_rpow {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    cyclicA p t ^ p = t ^ p + 2 := by
  rw [cyclicA, ← Real.rpow_mul (by positivity : 0 ≤ t ^ p + 2),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Raising `cyclicB` to the `p`-th power recovers `2|1-t|^p + 2^p`. -/
theorem cyclicB_rpow {p : ℝ} (hp : 0 < p) (t : ℝ) :
    cyclicB p t ^ p = 2 * |1 - t| ^ p + (2 : ℝ) ^ p := by
  rw [cyclicB, ← Real.rpow_mul (by positivity :
    0 ≤ 2 * |1 - t| ^ p + (2 : ℝ) ^ p), one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The denominator of the cyclic ratio is strictly positive for `p > 1`. -/
theorem cyclic_denominator_pos {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    0 < 6 * cyclicA p t - 3 * cyclicB p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have habs : |1 - t| ^ p ≤ 1 + t ^ p := by
    rcases le_total t 1 with h | h
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ 1 by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith) hp0.le
      rw [Real.one_rpow] at hpow
      linarith [Real.rpow_nonneg ht p]
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ t by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith) hp0.le
      linarith
  have htwo : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp
  have hlt : cyclicB p t ^ p < (2 * cyclicA p t) ^ p := by
    rw [cyclicB_rpow hp0, Real.mul_rpow (by norm_num) (cyclicA_pos ht).le,
      cyclicA_rpow hp0 ht]
    nlinarith [Real.rpow_nonneg ht p]
  have h := (Real.rpow_lt_rpow_iff (cyclicB_nonneg p t)
    (mul_nonneg (by norm_num) (cyclicA_pos ht).le) hp0).mp hlt
  linarith

/-- `cyclicA p` is continuous in `t`. -/
theorem continuous_cyclicA {p : ℝ} (hp : 0 < p) : Continuous (cyclicA p) := by
  exact ((Real.continuous_rpow_const hp.le).add continuous_const).rpow_const
    (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- `cyclicB p` is continuous in `t`. -/
theorem continuous_cyclicB {p : ℝ} (hp : 0 < p) : Continuous (cyclicB p) := by
  apply Continuous.rpow_const _ (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))
  exact (continuous_const.mul
    ((continuous_const.sub continuous_id).abs.rpow_const
      (fun _ ↦ Or.inr hp.le))).add continuous_const

/-- `cyclicRatio p` is continuous on `[0, ∞)`. -/
theorem continuousOn_cyclicRatio {p : ℝ} (hp : 1 < p) :
    ContinuousOn (cyclicRatio p) (Set.Ici 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  apply ContinuousOn.div
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_const.sub continuous_id).abs)).continuousOn
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_cyclicB hp0))).continuousOn
  · intro t ht
    exact (cyclic_denominator_pos hp ht).ne'

/-- The cyclic constant is attained at some `t ∈ [1/2, 2]`. -/
theorem cyclic_maximum_attained {p : ℝ} (hp : 1 < p) :
    ∃ t ∈ Set.Icc (1 / 2 : ℝ) 2, cyclicRatio p t = cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun t ht ↦ by
      simp only [Set.mem_Ici]; linarith [ht.1])
  obtain ⟨t, ht, heq⟩ := isCompact_Icc.exists_sSup_image_eq
    (Set.nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 2)) hc
  exact ⟨t, ht, heq.symm⟩

/-- Every cyclic ratio on `[1/2, 2]` is at most `cyclicConstant p`. -/
theorem cyclicRatio_le_constant {p t : ℝ} (hp : 1 < p)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) : cyclicRatio p t ≤ cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun s hs ↦ by
      simp only [Set.mem_Ici]; linarith [hs.1])
  exact le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove
    (Set.mem_image_of_mem (cyclicRatio p) ht)

/-- At `t = 2`, the cyclic ratio equals 1. -/
theorem cyclicRatio_two (p : ℝ) : cyclicRatio p 2 = 1 := by
  have hA : 0 < cyclicA p 2 := cyclicA_pos (by norm_num)
  have hB : cyclicB p 2 = cyclicA p 2 := by
    norm_num [cyclicA, cyclicB, add_comm]
  rw [cyclicRatio, hB]
  norm_num only [sub_self, abs_zero, mul_zero, sub_zero]
  have hden : 6 * cyclicA p 2 - 3 * cyclicA p 2 = 3 * cyclicA p 2 := by ring
  rw [hden, div_self (by positivity)]

/-- The cyclic constant is at least 1. -/
theorem one_le_cyclicConstant {p : ℝ} (hp : 1 < p) : 1 ≤ cyclicConstant p := by
  rw [← cyclicRatio_two p]
  exact cyclicRatio_le_constant hp (by norm_num)


end HlawkaSchatten.DiagonalConstruction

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

open scoped BigOperators
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable def dualGradient (q x : ℝ) : ℝ :=
  (max x 0)^(q-1)-(max (-x) 0)^(q-1)

private theorem dualGradient_of_nonneg {q x : ℝ} (hq : 1 < q) (hx : 0 ≤ x) :
    dualGradient q x = x^(q-1) := by
  simp [dualGradient,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),
    Real.zero_rpow (sub_pos.mpr hq).ne']

private theorem dualGradient_of_nonpos {q x : ℝ} (hq : 1 < q) (hx : x ≤ 0) :
    dualGradient q x = -(-x)^(q-1) := by
  simp [dualGradient,max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),
    Real.zero_rpow (sub_pos.mpr hq).ne']

private theorem continuous_dualGradient {q : ℝ} (hq : 1 < q) :
    Continuous (dualGradient q) := by
  unfold dualGradient
  exact ((continuous_id.max continuous_const).rpow_const
    (fun _ => Or.inr (sub_pos.mpr hq).le)).sub
    ((continuous_id.neg.max continuous_const).rpow_const
      (fun _ => Or.inr (sub_pos.mpr hq).le))

private theorem dualGradient_mul {q x : ℝ} (hq : 1 < q) :
    dualGradient q x*x = moment q x := by
  have he : q-1+1 ≠ 0 := by linarith only [hq]
  rcases le_or_gt 0 x with hx | hx
  · rw [dualGradient_of_nonneg hq hx, moment,abs_of_nonneg hx,
      ← Real.rpow_add_one' hx he,sub_add_cancel]
  · rw [dualGradient_of_nonpos hq hx.le, moment,abs_of_neg hx]
    calc
      _ = (-x)^(q-1)*(-x) := by ring
      _ = _ := by rw [← Real.rpow_add_one' (neg_nonneg.mpr hx.le) he,sub_add_cancel]

private theorem abs_dualGradient {q x : ℝ} (hq : 1 < q) :
    |dualGradient q x| = |x|^(q-1) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [dualGradient_of_nonneg hq hx,abs_of_nonneg hx,
      abs_of_nonneg (Real.rpow_nonneg hx _)]
  · rw [dualGradient_of_nonpos hq hx.le,abs_neg,abs_of_neg hx,
      abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hx.le) _)]

private theorem balancing_center {q : ℝ} (hq : 1 < q) (w c : Fin 4 → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    ∃ h : ℝ, ∑ i, w i*dualGradient q ((c i-h)/2) = 0 := by
  let l := min (min (c 0) (c 1)) (min (c 2) (c 3))
  let u := max (max (c 0) (c 1)) (max (c 2) (c 3))
  have hl (i : Fin 4) : l ≤ c i := by fin_cases i <;> simp [l]
  have hu (i : Fin 4) : c i ≤ u := by fin_cases i <;> simp [u]
  let g (h : ℝ) := ∑ i, w i*dualGradient q ((c i-h)/2)
  have hc : Continuous g := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul ((continuous_dualGradient hq).comp
      ((continuous_const.sub continuous_id).div_const 2))
  have hgL : 0 ≤ g l := Finset.sum_nonneg fun i _ => by
    have hi : 0 ≤ (c i-l)/2 := by linarith only [hl i]
    rw [dualGradient_of_nonneg hq hi]
    exact mul_nonneg (hw i) (Real.rpow_nonneg hi _)
  have hgU : g u ≤ 0 := Finset.sum_nonpos fun i _ => by
    have hi : (c i-u)/2 ≤ 0 := by linarith only [hu i]
    rw [dualGradient_of_nonpos hq hi]
    exact mul_nonpos_of_nonneg_of_nonpos (hw i) (neg_nonpos.mpr
      (Real.rpow_nonneg (neg_nonneg.mpr hi) _))
  have hz := intermediate_value_Icc' ((hl 0).trans (hu 0)) hc.continuousOn
    (show (0:ℝ) ∈ Icc (g u) (g l) from ⟨hgU,hgL⟩)
  obtain ⟨h,_,hh⟩ := hz
  exact ⟨h,hh⟩

/-- The scalar moment inequality on the zero-sum subspace gives a translation budget. -/
theorem scalar_budget_of_primal_moment {p q k : ℝ} (hpq : p.HolderConjugate q)
    (w : Fin 4 → ℝ) (α : Fin 3 → ℝ) (hw : ∀ i, 0 < w i)
    (hα : ∀ j, 0 < α j) (hs : ∑ j, α j ≤ k)
    (hprimal : ∀ f : Fin 4 → ℝ, f 0+f 1+f 2+f 3=0 →
      (∑ j, (α j)^(1-p)*moment p (![f 0+f 1,f 0+f 2,f 0+f 3] j)) ≤
        ∑ i, (w i)^(1-p)*moment p (f i)) :
    ScalarBudget q w k := by
  refine ⟨α,fun j => (hα j).le,hs,?_⟩
  intro x
  let c := signCenters (x 0) (x 1) (x 2)
  have hq := hpq.symm.lt
  obtain ⟨h,hzero⟩ := balancing_center hq w c (fun i => (hw i).le)
  refine ⟨h,?_⟩
  let d (i : Fin 4) := (c i-h)/2
  let f (i : Fin 4) := w i*dualGradient q (d i)
  let y : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 0+f 3]
  let U := ∑ i, w i*moment q (d i)
  let W := ∑ j, α j*moment q (x j)
  have hU : 0 ≤ U := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i).le (Real.rpow_nonneg (abs_nonneg _) _)
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hα i).le (Real.rpow_nonneg (abs_nonneg _) _)
  have hf : f 0+f 1+f 2+f 3=0 := by simpa only [Fin.sum_univ_four] using hzero
  have hf_power (i : Fin 4) : (w i)^(1-p)*moment p (f i) = w i*moment q (d i) := by
    unfold f moment
    rw [abs_mul,abs_of_pos (hw i),abs_dualGradient hq,Real.mul_rpow (hw i).le
      (Real.rpow_nonneg (abs_nonneg _) _),← Real.rpow_mul (abs_nonneg _),
      hpq.symm.sub_one_mul_conj,← mul_assoc,← Real.rpow_add (hw i)]
    ring_nf
    rw [Real.rpow_one,mul_comm]
  have hUY : (∑ j, (α j)^(1-p)*moment p (y j)) ≤ U := by
    have hp := hprimal f hf
    simpa only [y,U,hf_power] using hp
  have hPair : U = ∑ j, x j*y j := by
    have hterm (i : Fin 4) : w i*moment q (d i) = d i*f i := by
      rw [← dualGradient_mul hq]
      dsimp only [f]
      ring
    simp_rw [U,hterm]
    rw [Fin.sum_univ_four,Fin.sum_univ_three]
    change
      ((x 0+x 1+x 2-h)/2)*f 0+((x 0-x 1-x 2-h)/2)*f 1+
        ((-x 0+x 1-x 2-h)/2)*f 2+((-x 0-x 1+x 2-h)/2)*f 3 =
        x 0*(f 0+f 1)+x 1*(f 0+f 2)+x 2*(f 0+f 3)
    linear_combination (-(x 0+x 1+x 2+h)/2)*hf
  let a (j : Fin 3) := (α j)^(1/q)*x j
  let b (j : Fin 3) := (α j)^(-(1/q))*y j
  have hpq' : (-(1/q))*p = 1-p := by
    rw [neg_mul, one_div,inv_mul_eq_div,hpq.div_conj_eq_sub_one]
    ring
  have hprod (j : Fin 3) : a j*b j=x j*y j := by
    dsimp only [a,b]
    calc
      _ = ((α j)^(1/q)*(α j)^(-(1/q)))*(x j*y j) := by ring
      _ = _ := by rw [← Real.rpow_add (hα j),add_neg_cancel,Real.rpow_zero,one_mul]
  have ha (j : Fin 3) : |a j|^q=α j*moment q (x j) := by
    dsimp only [a,moment]
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (hα j).le _),
      Real.mul_rpow (Real.rpow_nonneg (hα j).le _) (abs_nonneg _),
      ← Real.rpow_mul (hα j).le,one_div_mul_cancel (ne_of_gt (zero_lt_one.trans hq)),
      Real.rpow_one]
  have hb (j : Fin 3) : |b j|^p=(α j)^(1-p)*moment p (y j) := by
    dsimp only [b,moment]
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (hα j).le _),
      Real.mul_rpow (Real.rpow_nonneg (hα j).le _) (abs_nonneg _),
      ← Real.rpow_mul (hα j).le,hpq']
  have hUV : U ≤ W^(1/q)*U^(1/p) := by
    have hh := Real.inner_le_Lp_mul_Lq Finset.univ a b hpq.symm
    simp_rw [hprod,ha,hb,← hPair] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ =>
        mul_nonneg (Real.rpow_nonneg (hα i).le _) (Real.rpow_nonneg (abs_nonneg _) _))
        hUY (one_div_nonneg.mpr (zero_lt_one.trans hpq.lt).le)) (Real.rpow_nonneg hW _))
  change U ≤ W
  rcases hU.eq_or_lt with h | h
  · rwa [← h]
  · have hpow : U^(1/q)*U^(1/p) = U := by
      rw [← Real.rpow_add h,one_div,one_div,add_comm,
        hpq.inv_add_inv_eq_one,Real.rpow_one]
    have hcomp := hpow.le.trans hUV
    have hl := le_of_mul_le_mul_right hcomp (Real.rpow_pos_of_pos h (1/p))
    exact (Real.rpow_le_rpow_iff hU hW (by positivity : 0 < 1/q)).mp hl


end HlawkaSchatten.Threshold

open scoped BigOperators

namespace HlawkaSchatten.Threshold

open HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 4000000

private theorem conjugate_neg_power {p q : ℝ} (hpq : p.HolderConjugate q) :
    -(1/q)*p = 1-p := by
  rw [neg_mul,one_div,inv_mul_eq_div,hpq.div_conj_eq_sub_one]
  ring

noncomputable def symmetricWeight (r s : ℝ) : Fin 4 → ℝ := ![r,s,s,s]

noncomputable def symmetricCoefficient (q K r s : ℝ) : ℝ :=
  (r+3*s*(2*K-1)^q)/(3*K^q)

/-- A cyclic norm comparison gives the corresponding weighted scalar power comparison. -/
theorem symmetric_powered_of_cyclic_comparison {p q K r s : ℝ}
    (hpq : p.HolderConjugate q) (hK : 1 ≤ K) (hr : 0 < r) (hs : 0 < s)
    (f : Fin 4 → ℝ) (hf : f 0+f 1+f 2+f 3=0)
    (hc : 3*K*lpNorm p (![f 1+f 2,f 1+f 3,f 2+f 3] : Fin 3 → ℝ) ≤
      3*(2*K-1)*lpNorm p (![f 1,f 2,f 3] : Fin 3 → ℝ) + (3:ℝ)^(1/p)*|f 1+f 2+f 3|) :
    (∑ j : Fin 3, (symmetricCoefficient q K r s)^(1-p)*
      moment p (![f 0+f 1,f 0+f 2,f 0+f 3] j)) ≤
      ∑ i, (symmetricWeight r s i)^(1-p)*moment p (f i) := by
  let w : Fin 4 → ℝ := ![r,s,s,s]
  let μ := 2*K-1
  let M := r+3*s*μ^q
  let D := 3*K^q
  let α := M/D
  have hp : 0 < p := zero_lt_one.trans hpq.lt
  have hq : 0 < q := zero_lt_one.trans hpq.symm.lt
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hμ : 0 < μ := by dsimp [μ]; linarith only [hK]
  have hM : 0 < M := add_pos_of_pos_of_nonneg hr
    (mul_nonneg (by positivity) (Real.rpow_nonneg hμ.le q))
  have hD : 0 < D := mul_pos (by norm_num) (Real.rpow_pos_of_pos hK' q)
  have hα : 0 < α := div_pos hM hD
  have hw (i : Fin 4) : 0 < w i := by
    fin_cases i
    · exact hr
    · exact hs
    · exact hs
    · exact hs
  let y : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 0+f 3]
  let N := lpNorm p (![f 1,f 2,f 3] : Fin 3 → ℝ)
  let P := lpNorm p y
  let T := (3:ℝ)^(1/p)*|f 0|
  let R := ∑ i, (w i)^(1-p)*moment p (f i)
  have hN0 : 0 ≤ N := lpNorm_nonneg _ _
  have hP0 : 0 ≤ P := lpNorm_nonneg _ _
  have hT0 : 0 ≤ T := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (abs_nonneg _)
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ => mul_nonneg
    (Real.rpow_nonneg (hw i).le _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hN : N^p=moment p (f 1)+moment p (f 2)+moment p (f 3) := by
    rw [lpNorm_rpow hp,Fin.sum_univ_three]
    simp [moment,Real.norm_eq_abs]
  have hP : P^p=∑ j, moment p (y j) := by
    simpa only [moment,Real.norm_eq_abs] using lpNorm_rpow hp y
  have hT : T^p=3*moment p (f 0) := by
    dsimp only [T,moment]
    rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (abs_nonneg _),
      ← Real.rpow_mul (by norm_num : 0 ≤ (3:ℝ)),one_div_mul_cancel hp.ne',Real.rpow_one]
  have hsum : f 1+f 2+f 3= -f 0 := by linarith only [hf]
  have hCompare : 3*K*P ≤ 3*μ*N+T := by
    have H := hc
    have h1 : f 0+f 1= -(f 2+f 3) := by linarith only [hf]
    have h2 : f 0+f 2= -(f 1+f 3) := by linarith only [hf]
    have h3 : f 0+f 3= -(f 1+f 2) := by linarith only [hf]
    have hy : P=lpNorm p (![f 1+f 2,f 1+f 3,f 2+f 3] : Fin 3 → ℝ) := by
      simp only [P,y,lpNorm,Fin.sum_univ_three]
      change (‖f 0+f 1‖^p+‖f 0+f 2‖^p+‖f 0+f 3‖^p)^(1/p) =
        (‖f 1+f 2‖^p+‖f 1+f 3‖^p+‖f 2+f 3‖^p)^(1/p)
      rw [h1,h2,h3]
      simp only [norm_neg]
      congr 1
      ring
    simpa only [μ,N,T,hy,hsum,abs_neg] using H
  let a : Fin 4 → ℝ := ![1,μ,μ,μ]
  let n : Fin 4 → ℝ := ![T,N,N,N]
  let A (i : Fin 4) := a i*(w i)^(1/q)
  let B (i : Fin 4) := n i*(w i)^(-(1/q))
  have ha (i : Fin 4) : 0 ≤ a i := by
    fin_cases i
    · exact zero_le_one
    · exact hμ.le
    · exact hμ.le
    · exact hμ.le
  have hn (i : Fin 4) : 0 ≤ n i := by
    fin_cases i
    · exact hT0
    · exact hN0
    · exact hN0
    · exact hN0
  have hA (i : Fin 4) : |A i|^q = (a i)^q*w i := by
    dsimp only [A]
    rw [abs_of_nonneg (mul_nonneg (ha i) (Real.rpow_nonneg (hw i).le _)),
      Real.mul_rpow (ha i) (Real.rpow_nonneg (hw i).le _),
      ← Real.rpow_mul (hw i).le,one_div_mul_cancel hq.ne',Real.rpow_one]
  have hB (i : Fin 4) : |B i|^p = (n i)^p*(w i)^(1-p) := by
    dsimp only [B]
    rw [abs_of_nonneg (mul_nonneg (hn i) (Real.rpow_nonneg (hw i).le _)),
      Real.mul_rpow (hn i) (Real.rpow_nonneg (hw i).le _),
      ← Real.rpow_mul (hw i).le,conjugate_neg_power hpq]
  have hAB (i : Fin 4) : A i*B i=a i*n i := by
    dsimp only [A,B]
    calc
      _ = a i*n i*((w i)^(1/q)*(w i)^(-(1/q))) := by ring
      _ = _ := by rw [← Real.rpow_add (hw i),add_neg_cancel,Real.rpow_zero,mul_one]
  have hAS : (∑ i, (a i)^q*w i)=M := by
    rw [Fin.sum_univ_four]
    change (1:ℝ)^q*r+μ^q*s+μ^q*s+μ^q*s = M
    simp only [Real.one_rpow,one_mul,M]
    ring
  have hBS : (∑ i, (n i)^p*(w i)^(1-p))=3*R := by
    rw [Fin.sum_univ_four]
    change T^p*r^(1-p)+N^p*s^(1-p)+N^p*s^(1-p)+N^p*s^(1-p) = 3*R
    rw [hT,hN]
    unfold R
    rw [Fin.sum_univ_four]
    change _ = 3*(r^(1-p)*moment p (f 0)+s^(1-p)*moment p (f 1)+
      s^(1-p)*moment p (f 2)+s^(1-p)*moment p (f 3))
    ring
  have hABS : (∑ i, a i*n i) = 3*μ*N+T := by
    rw [Fin.sum_univ_four]
    change 1*T+μ*N+μ*N+μ*N = _
    ring
  have hHolder : 3*K*P ≤ M^(1/q)*(3*R)^(1/p) := by
    have H := Real.inner_le_Lp_mul_Lq Finset.univ A B hpq.symm
    simp_rw [hAB,hA,hB,hAS,hBS,hABS] at H
    exact hCompare.trans H
  have hScaled : (3*K)^p*P^p ≤ M^(p-1)*(3*R) := by
    have H := Real.rpow_le_rpow (mul_nonneg (by positivity) hP0) hHolder hp.le
    rw [Real.mul_rpow (by positivity : 0 ≤ 3*K) hP0,
      Real.mul_rpow (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul hM.le,← Real.rpow_mul (by positivity : 0 ≤ 3*R),
      one_div_mul_cancel hp.ne',Real.rpow_one] at H
    rwa [one_div,inv_mul_eq_div,hpq.div_conj_eq_sub_one] at H
  have hScale : (3*K)^p=3*D^(p-1) := by
    dsimp only [D]
    rw [Real.mul_rpow (by norm_num : 0 ≤ (3:ℝ)) hK'.le,
      Real.mul_rpow (by norm_num : 0 ≤ (3:ℝ)) (Real.rpow_nonneg hK'.le _),
      ← Real.rpow_mul hK'.le,mul_comm q (p-1),hpq.sub_one_mul_conj]
    have h3 : (3:ℝ)^p = (3:ℝ)^(p-1)*3 := by
      rw [← Real.rpow_add_one (by norm_num : (3:ℝ)≠0) (p-1),sub_add_cancel]
    rw [h3]
    ring
  have hCore : D^(p-1)*P^p ≤ M^(p-1)*R := by
    rw [hScale] at hScaled
    linarith only [hScaled]
  have hαeq : α^(1-p) = (D/M)^(p-1) := by
    rw [show 1-p= -(p-1) by ring, Real.rpow_neg hα.le]
    dsimp only [α]
    rw [← Real.inv_rpow (div_nonneg hM.le hD.le),inv_div]
  have hFinal : α^(1-p)*P^p ≤ R := by
    rw [hαeq,Real.div_rpow hD.le hM.le, div_mul_eq_mul_div]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hM (p-1))).mpr (by
      simpa only [mul_comm] using hCore)
  change (∑ j, α^(1-p)*moment p (y j)) ≤ R
  simpa only [hP,Finset.mul_sum] using hFinal


/-- Cyclic scalar comparisons certify all symmetric light transformed weights. -/
theorem symmetric_budget_of_cyclic_comparison {p q K r s : ℝ}
    (hpq : p.HolderConjugate q) (hK : 1 ≤ K) (hr : 0 < r) (hs : 0 < s)
    (hc : ∀ x y z : ℝ, 3*K*lpNorm p (![x+y,x+z,y+z] : Fin 3 → ℝ) ≤
      3*(2*K-1)*lpNorm p (![x,y,z] : Fin 3 → ℝ) + (3:ℝ)^(1/p)*|x+y+z|) :
    ScalarBudget q (symmetricWeight r s) ((r+3*s*(2*K-1)^q)/K^q) := by
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hμ : 0 < 2*K-1 := by linarith only [hK]
  have hα : 0 < symmetricCoefficient q K r s := by
    unfold symmetricCoefficient
    exact div_pos (add_pos_of_pos_of_nonneg hr
      (mul_nonneg (by positivity) (Real.rpow_nonneg hμ.le _)))
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos hK' _))
  have hw (i : Fin 4) : 0 < symmetricWeight r s i := by
    fin_cases i
    · exact hr
    · exact hs
    · exact hs
    · exact hs
  refine scalar_budget_of_primal_moment hpq _ (fun _ => symmetricCoefficient q K r s)
    hw (fun _ => hα) ?_ ?_
  · rw [Fin.sum_univ_three]
    apply le_of_eq
    dsimp only [symmetricCoefficient]
    field_simp [(Real.rpow_pos_of_pos hK' q).ne']
    ring
  · intro f hf
    exact symmetric_powered_of_cyclic_comparison hpq hK hr hs f hf (hc _ _ _)


end HlawkaSchatten.Threshold

open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private noncomputable def signedSlope (p x : ℝ) : ℝ :=
  if 0 ≤ x then x^(p-1) else -(-x)^(p-1)

private theorem signedSlope_eq {p x : ℝ} (hp : 2 < p) :
    signedSlope p x = |x|^(p-2)*x := by
  have h : p-2+1=p-1 := by ring
  have hne : p-2+1≠0 := by linarith only [hp]
  by_cases hx : 0 ≤ x
  · rw [signedSlope,if_pos hx,abs_of_nonneg hx,← h,Real.rpow_add_one' hx hne]
  · have hx' := lt_of_not_ge hx
    rw [signedSlope,if_neg hx,abs_of_neg hx',← h]
    rw [Real.rpow_add_one' (neg_nonneg.mpr hx'.le) hne]
    ring

private theorem moment_nonneg' (p x : ℝ) : 0 ≤ moment p x :=
  Real.rpow_nonneg (abs_nonneg _) _

private theorem hasDerivAt_moment {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (moment p) (p*signedSlope p x) x := by
  rw [signedSlope_eq hp]
  change HasDerivAt (fun t : ℝ => |t|^p) (p*(|x|^(p-2)*x)) x
  simpa only [mul_assoc] using (hasDerivAt_abs_rpow x (show 1 < p by linarith only [hp]))

private theorem continuous_moment {p : ℝ} (hp : 2 < p) : Continuous (moment p) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_moment hp x).continuousAt

private noncomputable def centeredGap (p h u : ℝ) : ℝ :=
  moment p (h+u)+moment p (h-u)-2*moment p h

private theorem centeredGap_nonneg {p : ℝ} (hp : 1 ≤ p) (h u : ℝ) :
    0 ≤ centeredGap p h u := by
  have H := (moment_convex hp).2 (mem_univ (h+u)) (mem_univ (h-u))
    (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num)
    (show (1:ℝ)/2+1/2=1 by norm_num)
  simp only [smul_eq_mul,show (1:ℝ)/2*(h+u)+1/2*(h-u)=h by ring] at H
  unfold centeredGap
  linarith only [H]

private theorem centeredGap_abs_left (p h u : ℝ) :
    centeredGap p |h| u = centeredGap p h u := by
  rcases le_or_gt 0 h with hh | hh
  · rw [abs_of_nonneg hh]
  · rw [abs_of_neg hh]
    unfold centeredGap
    rw [show -h+u= -(h-u) by ring,show -h-u= -(h+u) by ring]
    simp only [moment_even]
    ring

private theorem centeredGap_abs_right (p h u : ℝ) :
    centeredGap p h |u| = centeredGap p h u := by
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_neg hu]
    unfold centeredGap
    rw [show h+-u=h-u by ring,show h- -u=h+u by ring]
    ring

private theorem centeredGap_mono {p u : ℝ} (hp : 2 < p) (hu : 0 ≤ u) :
    MonotoneOn (fun h => centeredGap p h u) (Ici 0) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hp1 : 1 ≤ p-1 := by linarith only [hp]
  let L (h : ℝ) := p*(signedSlope p (h+u)+signedSlope p (h-u)-2*signedSlope p h)
  have deriv (h : ℝ) : HasDerivAt (fun h => centeredGap p h u) (L h) h := by
    have hl := (hasDerivAt_moment hp (h+u)).comp h ((hasDerivAt_id h).add_const u)
    have hr := (hasDerivAt_moment hp (h-u)).comp h ((hasDerivAt_id h).sub_const u)
    have hc := (hasDerivAt_moment hp h).const_mul 2
    have H := (hl.add hr).sub hc
    convert H using 1 <;> try rfl
    unfold L
    ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun h _ => (deriv h).continuousAt.continuousWithinAt)
    (fun h _ => (deriv h).hasDerivWithinAt)
  intro h hh
  have hh0 : 0 ≤ h := interior_subset hh
  have hp0' : 0 ≤ p-1 := zero_le_one.trans hp1
  apply mul_nonneg hp0.le
  simp only [signedSlope,if_pos hh0,if_pos (add_nonneg hh0 hu)]
  by_cases hhu : u≤h
  · rw [if_pos (sub_nonneg.mpr hhu)]
    have H := (convexOn_rpow hp1).2
      (show h+u ∈ Ici 0 from add_nonneg hh0 hu)
      (show h-u ∈ Ici 0 from sub_nonneg.mpr hhu)
      (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num)
      (show (1:ℝ)/2+1/2=1 by norm_num)
    simp only [smul_eq_mul, show (1:ℝ)/2*(h+u)+1/2*(h-u)=h by ring] at H
    linarith only [H]
  · have hh'u := lt_of_not_ge hhu
    rw [if_neg (sub_neg.mpr hh'u).not_ge,neg_sub]
    have HA := Real.add_rpow_le_rpow_add (show 0 ≤ 2*h by positivity) (sub_nonneg.mpr hh'u.le) hp1
    rw [show 2*h+(u-h)=h+u by ring,Real.mul_rpow (by norm_num) hh0] at HA
    have HB : (2:ℝ)≤(2:ℝ)^(p-1) := by
      have H := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hp1
      simpa only [Real.rpow_one] using H
    have HC := mul_le_mul_of_nonneg_right HB (Real.rpow_nonneg hh0 (p-1))
    linarith only [HA,HC]

noncomputable def mixedDefect (p A C a b c : ℝ) : ℝ :=
  A*(moment p a+moment p b+moment p c)+C*moment p (b+c-a)-
    (moment p (b-a)+moment p (c-a)+moment p (b+c))

private theorem mixed_split {p A C a b c : ℝ} (hp : 2 < p) (hA : 1 ≤ A)
    (ha : 0 ≤ a) (ha' : a ≤ 2) (hs : b+c=2) :
    mixedDefect p A C a 1 1 ≤ mixedDefect p A C a b c := by
  let u := b-1
  have hb' : b=1+u := by dsimp [u]; ring
  have hc' : c=1-u := by dsimp [u]; linarith only [hs]
  have hu0 : 0 ≤ |u| := abs_nonneg _
  have hh0 : 0 ≤ |1-a| := abs_nonneg _
  have hh1 : |1-a|≤1 := abs_le.mpr (by constructor <;> linarith only [ha,ha'])
  have hGap := centeredGap_mono hp hu0 (show |1-a|∈Ici 0 from hh0)
    (show (1:ℝ)∈Ici 0 by norm_num) hh1
  change centeredGap p |1-a| |u| ≤ centeredGap p 1 |u| at hGap
  simp only [centeredGap_abs_right,centeredGap_abs_left] at hGap
  have he : mixedDefect p A C a b c - mixedDefect p A C a 1 1 =
      A*centeredGap p 1 u-centeredGap p (1-a) u := by
    unfold mixedDefect centeredGap
    rw [hs,hb',hc']
    norm_num
    rw [show 1+u-a=1-a+u by ring,show 1-u-a=1-a-u by ring]
    ring
  have hnon := centeredGap_nonneg (p:=p) (by linarith only [hp]) 1 u
  have hmul := mul_le_mul_of_nonneg_right hA hnon
  linarith only [he,hmul,hGap]

private theorem mixed_outer_monotone {p A C b c : ℝ} (hp : 2 < p)
    (hA : 1 ≤ A) (hAC : 2 ≤ A+C) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : b+c=2) :
    MonotoneOn (fun a => mixedDefect p A C a b c) (Ici 2) := by
  let L (a : ℝ) := p*(A*signedSlope p a-C*signedSlope p (b+c-a)+
    signedSlope p (b-a)+signedSlope p (c-a))
  have deriv (a : ℝ) : HasDerivAt (fun a => mixedDefect p A C a b c) (L a) a := by
    have h := hasDerivAt_moment hp a
    have hsum := (hasDerivAt_moment hp (b+c-a)).comp a ((hasDerivAt_id a).const_sub (b+c))
    have hb' := (hasDerivAt_moment hp (b-a)).comp a ((hasDerivAt_id a).const_sub b)
    have hc' := (hasDerivAt_moment hp (c-a)).comp a ((hasDerivAt_id a).const_sub c)
    have H := (((h.add_const (moment p b)).add_const (moment p c)).const_mul A).add
      (hsum.const_mul C) |>.sub ((hb'.add hc').add_const (moment p (b+c)))
    convert H using 1 <;> try rfl
    unfold L
    ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 2)
    (fun x _ => (deriv x).continuousAt.continuousWithinAt)
    (fun x _ => (deriv x).hasDerivWithinAt)
  intro a ha
  have ha2 : 2≤a := interior_subset ha
  have ha0 : 0≤a := by linarith only [ha2]
  have hsum : b+c-a≤0 := by linarith only [ha2,hs]
  have hba : b-a≤0 := by linarith only [ha2,hs,hc]
  have hca : c-a≤0 := by linarith only [ha2,hs,hb]
  have slope_eq (x : ℝ) (hx : x≤0) : signedSlope p x = -(-x)^(p-1) := by
    rcases lt_or_eq_of_le hx with h | rfl
    · simp [signedSlope, h.not_ge]
    · simp [signedSlope,Real.zero_rpow (by linarith only [hp] : p-1≠0)]
  show 0 ≤ L a
  unfold L
  rw [show signedSlope p a=a^(p-1) by simp [signedSlope,ha0],
    slope_eq _ hsum,slope_eq _ hba,slope_eq _ hca,neg_sub,neg_sub,neg_sub,hs]
  have hcv := convexOn_rpow (p:=p-1) (by linarith only [hp])
  have hc1 := hcv.2 (show a∈Ici 0 from ha0) (show a-2∈Ici 0 from sub_nonneg.mpr ha2)
    (div_nonneg hb (by norm_num : (0:ℝ)≤2)) (div_nonneg hc (by norm_num : (0:ℝ)≤2))
    (show b/2+c/2=1 by linarith only [hs])
  have hc2 := hcv.2 (show a∈Ici 0 from ha0) (show a-2∈Ici 0 from sub_nonneg.mpr ha2)
    (div_nonneg hc (by norm_num : (0:ℝ)≤2)) (div_nonneg hb (by norm_num : (0:ℝ)≤2))
    (show c/2+b/2=1 by linarith only [hs])
  simp only [smul_eq_mul,
    show b/2*a+c/2*(a-2)=a-c by linear_combination (a/2)*hs,
    show c/2*a+b/2*(a-2)=a-b by linear_combination (a/2)*hs] at hc1 hc2
  have hpair : (a-b)^(p-1)+(a-c)^(p-1) ≤ a^(p-1)+(a-2)^(p-1) := by
    calc
      _ ≤ _ := add_le_add hc2 hc1
      _ = (b/2+c/2)*(a^(p-1)+(a-2)^(p-1)) := by ring
      _ = _ := by rw [show b/2+c/2=1 by linarith only [hs],one_mul]
  have hp0 : 0 < p := by linarith only [hp]
  have hx : 0≤(a-2)^(p-1) := Real.rpow_nonneg (sub_nonneg.mpr ha2) _
  have hy : (a-2)^(p-1)≤a^(p-1) :=
    Real.rpow_le_rpow (sub_nonneg.mpr ha2) (by linarith) (by linarith only [hp])
  have H := mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hy)
  have H' := mul_nonneg (show 0≤A+C-2 by linarith only [hAC]) hx
  apply mul_nonneg hp0.le
  nlinarith only [H,H',hpair]

private theorem moment_scale (p scale x : ℝ) (hscale : 0≤scale) :
    moment p (scale*x)=scale^p*moment p x := by
  rw [moment,moment,abs_mul,abs_of_nonneg hscale,Real.mul_rpow hscale (abs_nonneg x)]

private theorem mixed_scale (p A C scale a b c : ℝ) (hscale : 0≤scale) :
    mixedDefect p A C (scale*a) (scale*b) (scale*c)=scale^p*mixedDefect p A C a b c := by
  unfold mixedDefect
  rw [show scale*b+scale*c-scale*a=scale*(b+c-a) by ring,show scale*b-scale*a=scale*(b-a) by ring,
    show scale*c-scale*a=scale*(c-a) by ring,show scale*b+scale*c=scale*(b+c) by ring]
  simp_rw [moment_scale p scale _ hscale]
  ring

/-- Mixed-sign scalar directions reduce to two equal nonnegative entries. -/
theorem mixed_scalar_of_equal {p A C : ℝ} (hp : 2 < p)
    (hA : 1 ≤ A) (hAC : 2 ≤ A+C)
    (heq : ∀ a : ℝ, 0≤a → a≤2 → 0≤mixedDefect p A C a 1 1)
    (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    0≤mixedDefect p A C a b c := by
  by_cases hs : b+c=0
  · have hzb : b=0 := by linarith only [hb,hc,hs]
    have hzc : c=0 := by linarith only [hb,hc,hs]
    have H := mul_nonneg (show 0≤A+C-2 by linarith only [hAC]) (moment_nonneg' p a)
    rw [hzb,hzc]
    unfold mixedDefect
    simp only [zero_add,zero_sub,moment,abs_neg,abs_zero,Real.zero_rpow
      (by linarith only [hp] : p≠0)] at *
    nlinarith only [H]
  · let scale := (b+c)/2
    have hl : 0<scale := by
      dsimp [scale]
      have H := (add_nonneg hb hc).lt_of_ne (Ne.symm hs)
      linarith only [H]
    let an := a/scale
    let bn := b/scale
    let cn := c/scale
    have ha' : 0≤an := div_nonneg ha hl.le
    have hb' : 0≤bn := div_nonneg hb hl.le
    have hc' : 0≤cn := div_nonneg hc hl.le
    have hsum : bn+cn=2 := by
      dsimp only [bn,cn,scale]
      field_simp [hs]
    have hnormalized : 0≤mixedDefect p A C an bn cn := by
      by_cases h : an≤2
      · exact (heq an ha' h).trans (mixed_split hp hA ha' h hsum)
      · have h2 : 0≤mixedDefect p A C 2 bn cn :=
          (heq 2 (by norm_num) le_rfl).trans
            (mixed_split hp hA (by norm_num) le_rfl hsum)
        exact h2.trans (mixed_outer_monotone hp hA hAC hb' hc' hsum
          (mem_Ici.mpr (le_refl (2:ℝ))) (mem_Ici.mpr (le_of_not_ge h)) (le_of_not_ge h))
    have he := mixed_scale p A C scale an bn cn hl.le
    have hascale : scale*an=a := mul_div_cancel₀ a hl.ne'
    have hbscale : scale*bn=b := mul_div_cancel₀ b hl.ne'
    have hcscale : scale*cn=c := mul_div_cancel₀ c hl.ne'
    rw [hascale,hbscale,hcscale] at he
    rw [he]
    exact mul_nonneg (Real.rpow_nonneg hl.le _) hnormalized


end HlawkaSchatten.Threshold

open scoped BigOperators
open Set

namespace HlawkaSchatten.Threshold

open HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

private theorem symmetric_cap_ge_one {q K r s : ℝ} (hq : 1 ≤ q) (hK : 1≤K)
    (hr : 0≤r) (hhalf : r≤1/2) (hs : r+3*s=1) :
    1 ≤ (r+3*s*(2*K-1)^q)/K^q := by
  have hK' : 0<K := zero_lt_one.trans_le hK
  let x := 1/K
  let y := 2-x
  have hx : 0 ≤ x := one_div_nonneg.mpr hK'.le
  have hx1 : x ≤ 1 := (div_le_one hK').mpr hK
  have hxy : x≤y := by dsimp [y]; linarith only [hx1]
  have hy : 0≤y := hx.trans hxy
  have hmean := (convexOn_rpow hq).2
    (show x∈Ici 0 from hx) (show y∈Ici 0 from hy)
    (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num)
    (show (1:ℝ)/2+1/2=1 by norm_num)
  have hxy1 : (1:ℝ)/2*x+1/2*y=1 := by dsimp [y]; ring
  simp only [smul_eq_mul,hxy1,Real.one_rpow] at hmean
  have hpos : 0≤(1/2-r)*(y^q-x^q) :=
    mul_nonneg (sub_nonneg.mpr hhalf)
      (sub_nonneg.mpr (Real.rpow_le_rpow hx hxy (zero_le_one.trans hq)))
  have hform : (r+3*s*(2*K-1)^q)/K^q=r*x^q+(1-r)*y^q := by
    have he : y=(2*K-1)/K := by
      dsimp [y,x]
      field_simp [hK'.ne']
    dsimp only [x]
    rw [he,Real.div_rpow zero_le_one hK'.le,Real.one_rpow,
      Real.div_rpow (by linarith only [hK] : 0≤2*K-1) hK'.le]
    field_simp [(Real.rpow_pos_of_pos hK' q).ne']
    nlinarith only [congrArg (fun z : ℝ => z*(2*K-1)^q) hs]
  rw [hform]
  nlinarith only [hmean,hpos]

private theorem coefficient_bounds {p q K r s : ℝ} (hpq : p.HolderConjugate q) (hp : 2<p)
    (hK : 1≤K) (hr : 1/4≤r) (hhalf : r≤1/2) (hs : 0<s) (ht : r+3*s=1) :
    let a := symmetricCoefficient q K r s
    0<a ∧ 1≤(a/s)^(p-1) ∧ 2≤(a/s)^(p-1)+(a/r)^(p-1) := by
  intro a
  have hr' : 0<r := (by norm_num : (0:ℝ)<1/4).trans_le hr
  have hcap := symmetric_cap_ge_one hpq.symm.lt.le hK hr'.le hhalf ht
  have ha : 1/3≤a := by
    have he : 3*a=(r+3*s*(2*K-1)^q)/K^q := by
      dsimp [a,symmetricCoefficient]
      field_simp [(Real.rpow_pos_of_pos (zero_lt_one.trans_le hK) q).ne']
    linarith only [hcap,he]
  have ha' : 0<a := (by norm_num : (0:ℝ)<1/3).trans_le ha
  have hAs : (4/3:ℝ)≤a/s := by
    apply (le_div_iff₀ hs).mpr
    linarith only [ha,hr,ht]
  have hCr : (2/3:ℝ)≤a/r := by
    apply (le_div_iff₀ hr').mpr
    linarith only [ha,hhalf]
  have hp1 : 1≤p-1 := by linarith only [hp]
  refine ⟨ha',?_,?_⟩
  · have h := Real.rpow_le_rpow zero_le_one ((by norm_num : (1:ℝ)≤4/3).trans hAs)
      (zero_le_one.trans hp1)
    simpa only [Real.one_rpow] using h
  · have hl := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤4/3) hAs (zero_le_one.trans hp1)
    have hr := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤2/3) hCr (zero_le_one.trans hp1)
    have h := (convexOn_rpow hp1).2
      (show (4/3:ℝ)∈Ici 0 by norm_num) (show (2/3:ℝ)∈Ici 0 by norm_num)
      (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num)
      (show (1:ℝ)/2+1/2=1 by norm_num)
    norm_num [smul_eq_mul] at h
    linarith only [h,hl,hr]

theorem symmetric_mixed_of_cyclic_slice {p q K r s : ℝ} (hpq : p.HolderConjugate q) (hp : 2<p)
    (hK : 1≤K) (hr : 1/4≤r) (hhalf : r≤1/2) (hs : 0<s) (ht : r+3*s=1)
    (hc : ∀ a : ℝ, 0≤a → a≤2 →
      3*K*lpNorm p (![1-a,1-a,2] : Fin 3 → ℝ) ≤
        3*(2*K-1)*lpNorm p (![-a,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-a|)
    (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc' : 0≤c) :
    let g := symmetricCoefficient q K r s
    0≤mixedDefect p ((g/s)^(p-1)) ((g/r)^(p-1)) a b c := by
  intro g
  obtain ⟨hg,hA,hAC⟩ := coefficient_bounds hpq hp hK hr hhalf hs ht
  have hr' : 0<r := (by norm_num : (0:ℝ)<1/4).trans_le hr
  refine mixed_scalar_of_equal hp hA hAC ?_ a b c ha hb hc'
  intro t hlo hhi
  let f : Fin 4 → ℝ := ![t-2,-t,1,1]
  have hf : f 0+f 1+f 2+f 3=0 := by
    change t-2+-t+1+1=0
    ring
  have hCyc : 3*K*lpNorm p (![f 1+f 2,f 1+f 3,f 2+f 3] : Fin 3 → ℝ) ≤
      3*(2*K-1)*lpNorm p (![f 1,f 2,f 3] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|f 1+f 2+f 3| := by
    change 3*K*lpNorm p (![-t+1,-t+1,1+1] : Fin 3 → ℝ) ≤
      3*(2*K-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|-t+1+1|
    rw [show -t+1+1=2-t by ring,show (1:ℝ)+1=2 by norm_num,show -t+1=1-t by ring]
    exact hc t hlo hhi
  have H := symmetric_powered_of_cyclic_comparison hpq hK hr' hs f hf hCyc
  rw [Fin.sum_univ_three,Fin.sum_univ_four] at H
  change g^(1-p)*moment p (t-2+-t)+g^(1-p)*moment p (t-2+1)+
    g^(1-p)*moment p (t-2+1) ≤ r^(1-p)*moment p (t-2)+
      s^(1-p)*moment p (-t)+s^(1-p)*moment p 1+s^(1-p)*moment p 1 at H
  rw [show t-2+-t= -(2:ℝ) by ring,show t-2+1= -(1-t) by ring,
    show t-2= -(2-t) by ring] at H
  simp only [moment_even] at H
  have hGP : 0≤g^(p-1) := Real.rpow_nonneg hg.le _
  have H' := mul_le_mul_of_nonneg_left H hGP
  have hcancel : g^(p-1)*g^(1-p)=1 := by
    rw [← Real.rpow_add hg,show p-1+(1-p)=0 by ring,Real.rpow_zero]
  have hratio (x : ℝ) (hx : 0<x) : g^(p-1)*x^(1-p)=(g/x)^(p-1) := by
    rw [show 1-p= -(p-1) by ring,Real.rpow_neg hx.le,Real.div_rpow hg.le hx.le,div_eq_mul_inv]
  have hh :
      moment p 2+moment p (1-t)+moment p (1-t) ≤
        (g/r)^(p-1)*moment p (2-t)+(g/s)^(p-1)*moment p t+
          (g/s)^(p-1)*moment p 1+(g/s)^(p-1)*moment p 1 := by
    simpa only [mul_add,← mul_assoc,hcancel,one_mul,hratio r hr',hratio s hs] using H'
  unfold mixedDefect
  rw [show (1:ℝ)+1=2 by norm_num]
  linarith only [hh]


end HlawkaSchatten.Threshold

namespace HlawkaSchatten.Threshold

open HlawkaSchatten.DiagonalRealBundle
set_option autoImplicit false
set_option exponentiation.threshold 1024

private theorem endpoint_from_supports {p a b lower upper u₂ u₃ : ℝ}
    (ha : 1 < a) (hab : a≤p) (hpb : p≤b) (hL : 0<lower)
    (hu₂ : 0<u₂) (hu₃ : 0<u₃)
    (hA : lower≤(2:ℝ)^(a-1)) (hU : (1+1/lower)^(1/a)≤upper)
    (hB₂ : (2:ℝ)^(1-1/b)≤u₂) (hB₃ : (3:ℝ)^(1-1/b)≤u₃)
    (hfinish : upper≤1/u₂+1/u₃) :
    (1+(2:ℝ)^(1-p))^(1/p) ≤ (2:ℝ)^(1/p-1)+(3:ℝ)^(1/p-1) := by
  have ha' : 0<a := zero_lt_one.trans ha
  have hp : 0<p := ha'.trans_le hab
  have hb : 0<b := hp.trans_le hpb
  have hpa : 1/p ≤ 1/a := one_div_le_one_div_of_le ha' hab
  have hbp : 1/b ≤ 1/p := one_div_le_one_div_of_le hp hpb
  have hlo : lower ≤ (2:ℝ)^(p-1) :=
    hA.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_sub_right hab 1))
  have hL' : (2:ℝ)^(1-p)≤1/lower := by
    rw [show 1-p= -(p-1) by ring,Real.rpow_neg (by norm_num : (0:ℝ)≤2),← one_div]
    exact one_div_le_one_div_of_le hL hlo
  have hleft : (1+(2:ℝ)^(1-p))^(1/p)≤upper := by
    calc
      _ ≤ (1+1/lower)^(1/p) := Real.rpow_le_rpow
        (by positivity) (add_le_add (le_refl (1:ℝ)) hL') (one_div_nonneg.mpr hp.le)
      _ ≤ (1+1/lower)^(1/a) := Real.rpow_le_rpow_of_exponent_le
        (by linarith only [one_div_nonneg.mpr hL.le]) hpa
      _ ≤ upper := hU
  have hright {x u : ℝ} (hx : 1 ≤ x) (hu : 0<u) (h : x^(1-1/b)≤u) :
      1/u ≤ x^(1/p-1) := by
    have hpos := Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) (1-1/p)
    have hl := (Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left hbp 1)).trans h
    have hw := one_div_le_one_div_of_le hpos hl
    simpa only [one_div,← Real.rpow_neg (zero_le_one.trans hx),
      neg_sub] using hw
  exact hleft.trans (hfinish.trans (add_le_add (hright (by norm_num) hu₂ hB₂)
    (hright (by norm_num) hu₃ hB₃)))

private theorem scalar_endpoint_0 {p : ℝ} (ha : (27/10:ℝ)≤p) (hb : p≤(121/40:ℝ)) :
    (1+(2:ℝ)^(1-p))^(1/p) ≤ (2:ℝ)^(1/p-1)+(3:ℝ)^(1/p-1) := by
  apply endpoint_from_supports (a:=(27/10:ℝ)) (b:=(121/40:ℝ))
    (lower:=(203063/62500:ℝ)) (upper:=(1104491/1000000:ℝ)) (u₂:=(1590437/1000000:ℝ)) (u₃:=(208639/100000:ℝ))
    (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(2:ℝ)) (X:=(203063/62500:ℝ))
        (by norm_num) 17 10 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · have H := rpow_le_of_pow_le (x:=(265563/203063:ℝ)) (X:=(1104491/1000000:ℝ))
        (by norm_num) (by norm_num) 10 27 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · have H := rpow_le_of_pow_le (x:=(2/1:ℝ)) (X:=(1590437/1000000:ℝ))
        (by norm_num) (by norm_num) 81 121 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · have H := rpow_le_of_pow_le (x:=(3/1:ℝ)) (X:=(208639/100000:ℝ))
        (by norm_num) (by norm_num) 81 121 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · norm_num

private theorem scalar_endpoint_1 {p : ℝ} (ha : (121/40:ℝ)≤p) (hb : p≤(67/20:ℝ)) :
    (1+(2:ℝ)^(1-p))^(1/p) ≤ (2:ℝ)^(1/p-1)+(3:ℝ)^(1/p-1) := by
  apply endpoint_from_supports (a:=(121/40:ℝ)) (b:=(67/20:ℝ))
    (lower:=(4069917/1000000:ℝ)) (upper:=(1075333/1000000:ℝ)) (u₂:=(406547/250000:ℝ)) (u₃:=(540303/250000:ℝ))
    (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(2:ℝ)) (X:=(4069917/1000000:ℝ))
        (by norm_num) 81 40 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · have H := rpow_le_of_pow_le (x:=(5069917/4069917:ℝ)) (X:=(1075333/1000000:ℝ))
        (by norm_num) (by norm_num) 40 121 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · have H := rpow_le_of_pow_le (x:=(2/1:ℝ)) (X:=(406547/250000:ℝ))
        (by norm_num) (by norm_num) 47 67 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · have H := rpow_le_of_pow_le (x:=(3/1:ℝ)) (X:=(540303/250000:ℝ))
        (by norm_num) (by norm_num) 47 67 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · norm_num

private theorem scalar_endpoint_2 {p : ℝ} (ha : (67/20:ℝ)≤p) (hb : p≤(281/80:ℝ)) :
    (1+(2:ℝ)^(1-p))^(1/p) ≤ (2:ℝ)^(1/p-1)+(3:ℝ)^(1/p-1) := by
  apply endpoint_from_supports (a:=(67/20:ℝ)) (b:=(281/80:ℝ))
    (lower:=(5098241/1000000:ℝ)) (upper:=(1054921/1000000:ℝ)) (u₂:=(1641829/1000000:ℝ)) (u₃:=(2194251/1000000:ℝ))
    (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(2:ℝ)) (X:=(5098241/1000000:ℝ))
        (by norm_num) 47 20 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · have H := rpow_le_of_pow_le (x:=(6098241/5098241:ℝ)) (X:=(1054921/1000000:ℝ))
        (by norm_num) (by norm_num) 20 67 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · have H := rpow_le_of_pow_le (x:=(2/1:ℝ)) (X:=(1641829/1000000:ℝ))
        (by norm_num) (by norm_num) 201 281 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · have H := rpow_le_of_pow_le (x:=(3/1:ℝ)) (X:=(2194251/1000000:ℝ))
        (by norm_num) (by norm_num) 201 281 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · norm_num

private theorem scalar_endpoint_3 {p : ℝ} (ha : (281/80:ℝ)≤p) (hb : p≤(147/40:ℝ)) :
    (1+(2:ℝ)^(1-p))^(1/p) ≤ (2:ℝ)^(1/p-1)+(3:ℝ)^(1/p-1) := by
  apply endpoint_from_supports (a:=(281/80:ℝ)) (b:=(147/40:ℝ))
    (lower:=(5706079/1000000:ℝ)) (upper:=(130881/125000:ℝ)) (u₂:=(828109/500000:ℝ)) (u₃:=(278101/125000:ℝ))
    (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(2:ℝ)) (X:=(5706079/1000000:ℝ))
        (by norm_num) 201 80 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · have H := rpow_le_of_pow_le (x:=(6706079/5706079:ℝ)) (X:=(130881/125000:ℝ))
        (by norm_num) (by norm_num) 80 281 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · have H := rpow_le_of_pow_le (x:=(2/1:ℝ)) (X:=(828109/500000:ℝ))
        (by norm_num) (by norm_num) 107 147 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · have H := rpow_le_of_pow_le (x:=(3/1:ℝ)) (X:=(278101/125000:ℝ))
        (by norm_num) (by norm_num) 107 147 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · norm_num

private theorem scalar_endpoint_4 {p : ℝ} (ha : (147/40:ℝ)≤p) (hb : p≤(307/80:ℝ)) :
    (1+(2:ℝ)^(1-p))^(1/p) ≤ (2:ℝ)^(1/p-1)+(3:ℝ)^(1/p-1) := by
  apply endpoint_from_supports (a:=(147/40:ℝ)) (b:=(307/80:ℝ))
    (lower:=(3193193/500000:ℝ)) (upper:=(1040379/1000000:ℝ)) (u₂:=(1669499/1000000:ℝ)) (u₃:=(2253151/1000000:ℝ))
    (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(2:ℝ)) (X:=(3193193/500000:ℝ))
        (by norm_num) 107 40 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · have H := rpow_le_of_pow_le (x:=(3693193/3193193:ℝ)) (X:=(1040379/1000000:ℝ))
        (by norm_num) (by norm_num) 40 147 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · have H := rpow_le_of_pow_le (x:=(2/1:ℝ)) (X:=(1669499/1000000:ℝ))
        (by norm_num) (by norm_num) 227 307 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · have H := rpow_le_of_pow_le (x:=(3/1:ℝ)) (X:=(2253151/1000000:ℝ))
        (by norm_num) (by norm_num) 227 307 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · norm_num

private theorem scalar_endpoint_5 {p : ℝ} (ha : (307/80:ℝ)≤p) (hb : p≤(627/160:ℝ)) :
    (1+(2:ℝ)^(1-p))^(1/p) ≤ (2:ℝ)^(1/p-1)+(3:ℝ)^(1/p-1) := by
  apply endpoint_from_supports (a:=(307/80:ℝ)) (b:=(627/160:ℝ))
    (lower:=(3573901/500000:ℝ)) (upper:=(129339/125000:ℝ)) (u₂:=(1675763/1000000:ℝ)) (u₃:=(453313/200000:ℝ))
    (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(2:ℝ)) (X:=(3573901/500000:ℝ))
        (by norm_num) 227 80 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · have H := rpow_le_of_pow_le (x:=(4073901/3573901:ℝ)) (X:=(129339/125000:ℝ))
        (by norm_num) (by norm_num) 80 307 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · have H := rpow_le_of_pow_le (x:=(2/1:ℝ)) (X:=(1675763/1000000:ℝ))
        (by norm_num) (by norm_num) 467 627 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · have H := rpow_le_of_pow_le (x:=(3/1:ℝ)) (X:=(453313/200000:ℝ))
        (by norm_num) (by norm_num) 467 627 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · norm_num

private theorem scalar_endpoint_6 {p : ℝ} (ha : (627/160:ℝ)≤p) (hb : p≤(4/1:ℝ)) :
    (1+(2:ℝ)^(1-p))^(1/p) ≤ (2:ℝ)^(1/p-1)+(3:ℝ)^(1/p-1) := by
  apply endpoint_from_supports (a:=(627/160:ℝ)) (b:=(4/1:ℝ))
    (lower:=(1512381/200000:ℝ)) (upper:=(1032203/1000000:ℝ)) (u₂:=(840897/500000:ℝ)) (u₃:=(2279509/1000000:ℝ))
    (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(2:ℝ)) (X:=(1512381/200000:ℝ))
        (by norm_num) 467 160 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · have H := rpow_le_of_pow_le (x:=(1712381/1512381:ℝ)) (X:=(1032203/1000000:ℝ))
        (by norm_num) (by norm_num) 160 627 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · have H := rpow_le_of_pow_le (x:=(2/1:ℝ)) (X:=(840897/500000:ℝ))
        (by norm_num) (by norm_num) 3 4 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · have H := rpow_le_of_pow_le (x:=(3/1:ℝ)) (X:=(2279509/1000000:ℝ))
        (by norm_num) (by norm_num) 3 4 (by norm_num) (by norm_num)
    convert H using 1 <;> norm_num
  · norm_num

theorem positive_scalar_boundary {p : ℝ} (hp : (27/10:ℝ)≤p) (hp4 : p≤4) :
    (1+(2:ℝ)^(1-p))^(1/p) ≤ (2:ℝ)^(1/p-1)+(3:ℝ)^(1/p-1) := by
  by_cases h0 : p≤(121/40:ℝ)
  · exact scalar_endpoint_0 hp h0
  by_cases h1 : p≤(67/20:ℝ)
  · exact scalar_endpoint_1 (le_of_not_ge h0) h1
  by_cases h2 : p≤(281/80:ℝ)
  · exact scalar_endpoint_2 (le_of_not_ge h1) h2
  by_cases h3 : p≤(147/40:ℝ)
  · exact scalar_endpoint_3 (le_of_not_ge h2) h3
  by_cases h4 : p≤(307/80:ℝ)
  · exact scalar_endpoint_4 (le_of_not_ge h3) h4
  by_cases h5 : p≤(627/160:ℝ)
  · exact scalar_endpoint_5 (le_of_not_ge h4) h5
  exact scalar_endpoint_6 (le_of_not_ge h5) (by simpa using hp4)


end HlawkaSchatten.Threshold

open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 6000000

noncomputable def positiveTripleNorm (p a b c : ℝ) : ℝ :=
  (a^p+b^p+c^p)^(1/p)

private noncomputable def pairedPower (p u : ℝ) : ℝ := (1+u)^p+(1-u)^p

private theorem pairedPower_deriv {p : ℝ} (hp : 1<p) (u : ℝ) :
    HasDerivAt (pairedPower p) (p*((1+u)^(p-1)-(1-u)^(p-1))) u := by
  have h₁ := (Real.hasDerivAt_rpow_const (p:=p) (x:=1+u) (Or.inr hp.le)).comp u
    ((hasDerivAt_id u).const_add 1)
  have h₂ := (Real.hasDerivAt_rpow_const (p:=p) (x:=1-u) (Or.inr hp.le)).comp u
    ((hasDerivAt_id u).const_sub 1)
  convert h₁.add h₂ using 1 <;> try rfl
  ring

private theorem pair_difference_mono {p : ℝ} (hp : 0≤p) :
    MonotoneOn (fun u : ℝ => (1+u)^p-(1-u)^p) (Icc 0 1) := by
  intro a ha b hb hab
  have h₁ := Real.rpow_le_rpow (show 0≤1+a by linarith only [ha.1])
    (show 1+a≤1+b by linarith only [hab]) hp
  have h₂ := Real.rpow_le_rpow (show 0≤1-b by linarith only [hb.2])
    (show 1-b≤1-a by linarith only [hab]) hp
  linarith only [h₁,h₂]

private theorem pairedGap_mono {p L : ℝ} (hp : 1<p) (hL : 1≤L) :
    MonotoneOn (fun u => pairedPower p u-pairedPower p (u/L)) (Icc 0 1) := by
  have hL' : 0<L := zero_lt_one.trans_le hL
  let G' (u : ℝ) := p*((1+u)^(p-1)-(1-u)^(p-1))
  let H' (u : ℝ) := G' u-(1/L)*G' (u/L)
  have hd (u : ℝ) : HasDerivAt (fun u => pairedPower p u-pairedPower p (u/L)) (H' u) u := by
    have h := (pairedPower_deriv hp u).sub
      ((pairedPower_deriv hp (u/L)).comp u ((hasDerivAt_id u).div_const L))
    convert h using 1 <;> try rfl
    dsimp [H',G']
    ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun u _ => (hd u).continuousAt.continuousWithinAt)
    (fun u _ => (hd u).hasDerivWithinAt)
  intro u hu
  have hu : u∈Icc (0:ℝ) 1 := interior_subset hu
  have huv : 0≤u/L := div_nonneg hu.1 hL'.le
  have hle : u/L≤u := (div_le_iff₀ hL').mpr (le_mul_of_one_le_right hu.1 hL)
  have hD := pair_difference_mono (sub_nonneg.mpr hp.le)
    (show u/L∈Icc 0 1 from ⟨huv,hle.trans hu.2⟩) hu hle
  have hnon : 0≤G' (u/L) := by
    have hh := Real.rpow_le_rpow (show 0≤1-u/L by linarith only [hu.2,hle])
      (show 1-u/L≤1+u/L by linarith only [huv]) (sub_nonneg.mpr hp.le)
    exact mul_nonneg (zero_lt_one.trans hp).le (sub_nonneg.mpr hh)
  have hD' : G' (u/L)≤G' u := mul_le_mul_of_nonneg_left hD (zero_lt_one.trans hp).le
  have hval : 1/L≤1 := (div_le_one hL').mpr hL
  have hmul := mul_le_mul_of_nonneg_right hval hnon
  dsimp only [H']
  linarith only [hD',hmul]

private theorem two_powers {p A : ℝ} (hp : 0<p) (hp4 : p≤4) (hA : 0≤A) (hA1 : A≤1) :
    (1+A*(1-A)/2)^p+A^p≤2 := by
  let X := 1+A*(1-A)/2
  have hX : 1≤X := by
    dsimp [X]
    nlinarith only [mul_nonneg hA (sub_nonneg.mpr hA1)]
  have hX' : X≤9/8 := by dsimp [X]; nlinarith only [sq_nonneg (A-1/2)]
  have hX0 : 0≤X := zero_le_one.trans hX
  have hxb : X^3+X^2+X+1 ≤ 4*(9/8:ℝ)^3 := by
    have h3 := pow_le_pow_left₀ hX0 hX' 3
    have h2 := pow_le_pow_left₀ hX0 hX' 2
    norm_num at h3 h2 ⊢
    linarith only [h3,h2,hX']
  have H := mul_le_mul_of_nonneg_left hxb (sub_nonneg.mpr hX)
  have H' : X^4-1≤3*A*(1-A) := by
    have hh := mul_nonneg (show 0≤(3:ℝ)-2*(9/8)^3 by norm_num)
      (mul_nonneg hA (sub_nonneg.mpr hA1))
    nlinarith only [H,hh,show X-1=A*(1-A)/2 by dsimp [X]; ring]
  have hAb : 3*A≤1+A+A^2+A^3 := by nlinarith only [sq_nonneg (1-A),pow_nonneg hA 3]
  have hA4 := mul_le_mul_of_nonneg_right hAb (sub_nonneg.mpr hA1)
  have h4 : X^4+A^4≤2 := by nlinarith only [H',hA4]
  have hh := (Real.concaveOn_rpow (show 0≤p/4 by positivity) (by linarith only [hp4])).2
    (show X^4∈Ici 0 from pow_nonneg hX0 _) (show A^4∈Ici 0 from pow_nonneg hA _)
    (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num)
    (show (1:ℝ)/2+1/2=1 by norm_num)
  have hL : (X^4)^(p/4)=X^p := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hX0]
    congr 1
    ring
  have hR : (A^4)^(p/4)=A^p := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hA]
    congr 1
    ring
  have havg : (1:ℝ)/2*X^4+1/2*A^4≤1 := by linarith only [h4]
  have hn : 0≤(1:ℝ)/2*X^4+1/2*A^4 := by positivity
  have hM := Real.rpow_le_rpow hn havg (show 0≤p/4 by positivity)
  simp only [smul_eq_mul,hL,hR] at hh
  rw [Real.one_rpow] at hM
  change X^p+A^p≤2
  linarith only [hh,hM]

private theorem scaled_powers {p A : ℝ} (hp : 1<p) (hp4 : p≤4) (hA : 0≤A) (hA1 : A≤1) :
    (2/(1+A))^p*(2+A^p) ≥ (2-A)^p+2*A^p := by
  let X := 1+A*(1-A)/2
  let Y := A*(1+A)/2
  have hA' : 0<1+A := by positivity
  have hX : 0≤X := by
    dsimp [X]
    positivity
  have hY : 0≤Y := by dsimp [Y]; positivity
  have hY1 : Y≤A := by dsimp [Y]; nlinarith only [mul_nonneg hA (sub_nonneg.mpr hA1)]
  have hb := two_powers (zero_lt_one.trans hp) hp4 hA hA1
  change X^p+A^p≤2 at hb
  have hYp := Real.rpow_le_rpow hY hY1 (zero_lt_one.trans hp).le
  have hsum : X^p+2*Y^p≤2+A^p := by linarith only [hb,hYp]
  have hscale : 0≤2/(1+A) := by positivity
  have hX' : (2/(1+A))*X=2-A := by dsimp [X]; field_simp; ring
  have hY' : (2/(1+A))*Y=A := by dsimp [Y]; field_simp
  have hh := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hscale p)
  rw [mul_add,show (2/(1+A))^p*(2*Y^p)=2*((2/(1+A))^p*Y^p) by ring,
      ← Real.mul_rpow hscale hX,← Real.mul_rpow hscale hY,hX',hY'] at hh
  exact hh

private theorem normalized_power_ratio {p A B : ℝ} (hp : 1<p) (hp4 : p≤4)
    (hA : 0≤A) (hA1 : A≤1) (hB : 0≤B) (hB1 : B≤1-A) :
    A^p+pairedPower p B ≤ (2/(1+A))^p+pairedPower p (B/(1+A)) := by
  have hA' : 0<1+A := by positivity
  have hmon := pairedGap_mono hp (show 1≤1+A by linarith)
    (show B∈Icc (0:ℝ) 1 from ⟨hB,by linarith only [hA,hB1]⟩)
    (show 1-A∈Icc (0:ℝ) 1 from ⟨sub_nonneg.mpr hA1,by linarith only [hA]⟩) hB1
  change pairedPower p B-pairedPower p (B/(1+A)) ≤
    pairedPower p (1-A)-pairedPower p ((1-A)/(1+A)) at hmon
  have hpos : 0≤2/(1+A) := by positivity
  have h₁ : 1+(1-A)/(1+A)=2/(1+A) := by field_simp; ring
  have h₂ : 1-(1-A)/(1+A)=2/(1+A)*A := by field_simp; ring
  have h₃ : 1+(1-A)=2-A := by ring
  have h₄ : 1-(1-A)=A := by ring
  simp only [pairedPower,h₁,h₂,h₃,h₄,Real.mul_rpow hpos hA] at hmon
  have hh := scaled_powers hp hp4 hA hA1
  unfold pairedPower
  nlinarith only [hmon,hh]

theorem positiveTripleNorm_nonneg (p : ℝ) {a b c : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    0≤positiveTripleNorm p a b c :=
  Real.rpow_nonneg (add_nonneg (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _))
    (Real.rpow_nonneg hc _)) _

theorem positiveTripleNorm_scale {p a b c L : ℝ} (hp : 0<p)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hL : 0≤L) :
    positiveTripleNorm p (L*a) (L*b) (L*c)=L*positiveTripleNorm p a b c := by
  unfold positiveTripleNorm
  rw [Real.mul_rpow hL ha,Real.mul_rpow hL hb,Real.mul_rpow hL hc,← mul_add,← mul_add,
    Real.mul_rpow (Real.rpow_nonneg hL _) (by positivity),
    ← Real.rpow_mul hL,mul_one_div_cancel hp.ne',Real.rpow_one]

theorem positiveTripleNorm_ratio {p a m u : ℝ} (hp : 1<p) (hp4 : p≤4)
    (hm : 0<m) (ha : 0≤a) (hao : a+2*m=1) (hu : 0≤u) (hu' : u≤m-a) :
    ((1-m)/m)*positiveTripleNorm p a (m+u) (m-u) ≤
      positiveTripleNorm p (1-a) (1-m+u) (1-m-u) := by
  let A := a/m
  let B := u/m
  have hp0 : 0<p := zero_lt_one.trans hp
  have hm' : 0<1-m := by linarith only [ha,hao]
  have hA : 0≤A := div_nonneg ha hm.le
  have hB : 0≤B := div_nonneg hu hm.le
  have hA1 : A≤1 := (div_le_one hm).mpr (by linarith only [hu,hu'])
  have hB1 : B≤1-A := by
    dsimp [A,B]
    rw [← div_self hm.ne' (a:=m),← sub_div]
    exact div_le_div_of_nonneg_right hu' hm.le
  have hB2 : B≤1 := by linarith only [hA,hB1]
  have hpairs := normalized_power_ratio hp hp4 hA hA1 hB hB1
  have hres : positiveTripleNorm p A (1+B) (1-B) ≤
      positiveTripleNorm p (2/(1+A)) (1+B/(1+A)) (1-B/(1+A)) := by
    unfold positiveTripleNorm pairedPower at *
    apply Real.rpow_le_rpow _ _ (one_div_nonneg.mpr hp0.le)
    · positivity
    · linarith only [hpairs]
  have hAB : 0≤B/(1+A) := div_nonneg hB (by positivity)
  have hAB' : B/(1+A)≤1 := (div_le_one (by positivity)).mpr (by linarith only [hB2,hA])
  have hN := positiveTripleNorm_scale (p:=p) hp0 hA (by positivity : 0≤1+B)
    (sub_nonneg.mpr hB2) hm.le
  have hP := positiveTripleNorm_scale (p:=p) hp0
    (by positivity : 0≤2/(1+A)) (by positivity : 0≤1+B/(1+A))
    (sub_nonneg.mpr hAB') hm'.le
  have hma : m*A=a := by dsimp [A]; field_simp
  have hmb : m*B=u := by dsimp [B]; field_simp
  have hscale : 1-m=m*(1+A) := by linarith only [hma,hao]
  have ham : (1-m)*(2/(1+A))=1-a := by
    rw [hscale]
    field_simp [show 1+A≠0 by positivity]
    linarith only [hao]
  have hbm : (1-m)*(B/(1+A))=u := by
    rw [hscale]
    field_simp [show 1+A≠0 by positivity]
    nlinarith only [hmb]
  rw [hma,show m*(1+B)=m+u by linarith only [hmb],show m*(1-B)=m-u by linarith only [hmb]] at hN
  rw [ham,show (1-m)*(1+B/(1+A))=1-m+u by linarith only [hbm],
      show (1-m)*(1-B/(1+A))=1-m-u by linarith only [hbm]] at hP
  rw [hN,hP]
  have hh := mul_le_mul_of_nonneg_left hres hm'.le
  calc
    _ = (1-m)*positiveTripleNorm p A (1+B) (1-B) := by field_simp
    _ ≤ _ := hh

private theorem hasDerivAt_positive_pair_norm {p a m u : ℝ}
    (hp : 1<p) (ha : 0≤a) (hplus : 0<m+u) (hminus : 0≤m-u) :
    HasDerivAt (fun u => positiveTripleNorm p a (m+u) (m-u))
      (((m+u)^(p-1)-(m-u)^(p-1))/(positiveTripleNorm p a (m+u) (m-u))^(p-1)) u := by
  let S := a^p+(m+u)^p+(m-u)^p
  have hp0 : 0<p := zero_lt_one.trans hp
  have hS : 0<S := add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos (Real.rpow_nonneg ha _) (Real.rpow_pos_of_pos hplus _))
    (Real.rpow_nonneg hminus _)
  have hleft := (Real.hasDerivAt_rpow_const (p:=p) (x:=m+u) (Or.inr hp.le)).comp u
    ((hasDerivAt_id u).const_add m)
  have hright := (Real.hasDerivAt_rpow_const (p:=p) (x:=m-u) (Or.inr hp.le)).comp u
    ((hasDerivAt_id u).const_sub m)
  have hSum := (hleft.const_add (a^p)).add hright
  have hDeriv := (Real.hasDerivAt_rpow_const (p:=1/p) (x:=S) (Or.inl hS.ne')).comp u hSum
  have hR : (S^(1/p))^(p-1)=S^(1-1/p) := by
    rw [← Real.rpow_mul hS.le]
    congr 1
    field_simp
  have hrecip : S^(1/p-1)=(S^(1-1/p))⁻¹ := by
    rw [show 1/p-1= -(1-1/p) by ring,Real.rpow_neg hS.le]
  convert hDeriv using 1 <;> try rfl
  change _ / (S^(1/p))^(p-1) = _ 
  rw [hR,div_eq_mul_inv,hrecip]
  field_simp
  <;> ring

/-- For a nonnegative scalar triple of sum one, averaging its two larger entries
does not decrease the difference of the two coordinate norms. -/
theorem positive_average_large_pair {p a m u : ℝ} (hp : 1<p) (hp4 : p≤4)
    (hm : 0<m) (ha : 0≤a) (hao : a+2*m=1) (hu : 0≤u) (hu' : u≤m-a) :
    positiveTripleNorm p (1-a) (1-m+u) (1-m-u)-positiveTripleNorm p a (m+u) (m-u) ≤
      positiveTripleNorm p (1-a) (1-m) (1-m)-positiveTripleNorm p a m m := by
  have hua : 0≤m-a := hu.trans hu'
  have hm' : 0<1-m := by linarith only [ha,hao]
  let N (x : ℝ) := positiveTripleNorm p a (m+x) (m-x)
  let D (x : ℝ) := positiveTripleNorm p (1-a) (1-m+x) (1-m-x)
  let F (x : ℝ) := D x-N x
  let der (x : ℝ) := ((1-m+x)^(p-1)-(1-m-x)^(p-1))/(D x)^(p-1)-
    ((m+x)^(p-1)-(m-x)^(p-1))/(N x)^(p-1)
  have hdiff (x : ℝ) (hx : x∈Icc 0 (m-a)) : HasDerivAt F (der x) x := by
    have ht : 0≤1-a := by linarith only [hao,hm]
    have hx0 := hx.1
    have hx1 := hx.2
    exact (hasDerivAt_positive_pair_norm hp ht
      (by linarith only [hm',hx0]) (by linarith only [hx1,hao,ha])).sub
      (hasDerivAt_positive_pair_norm hp ha
        (by linarith only [hm,hx0]) (by linarith only [hx1,ha]))
  have hanti : AntitoneOn F (Icc 0 (m-a)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x hx => (hdiff x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hdiff x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    have hx' : x∈Icc 0 (m-a) := interior_subset hx
    have hx0 := hx'.1
    have hx1 := hx'.2
    have hp0 : 0<p := zero_lt_one.trans hp
    have hpow : 0≤p-1 := sub_nonneg.mpr hp.le
    have hD : 0<D x := by
      have hplus : 0<1-m+x := by linarith only [hm',hx0]
      have ht : 0≤1-a := by linarith only [hao,hm]
      have hminus : 0≤1-m-x := by linarith only [hx1,hao,ha]
      have hs : 0< (1-a)^p+(1-m+x)^p+(1-m-x)^p := by positivity
      exact Real.rpow_pos_of_pos hs _
    have hN : 0<N x := by
      have hplus : 0<m+x := by linarith only [hm,hx0]
      have hminus : 0≤m-x := by linarith only [hx1,ha]
      have hs : 0<a^p+(m+x)^p+(m-x)^p := by positivity
      exact Real.rpow_pos_of_pos hs _
    have hratio := positiveTripleNorm_ratio hp hp4 hm ha hao hx0 hx1
    change ((1-m)/m)*N x ≤ D x at hratio
    have hn : x/m∈Icc (0:ℝ) 1 :=
      ⟨div_nonneg hx0 hm.le, (div_le_one hm).mpr (by linarith only [hx1,ha])⟩
    have hmle : m≤1-m := by linarith only [ha,hao]
    have hxk : x/(1-m)≤x/m := div_le_div_of_nonneg_left hx0 hm hmle
    have ht : x/(1-m)∈Icc (0:ℝ) 1 := ⟨div_nonneg hx0 hm'.le,hxk.trans hn.2⟩
    let S (t : ℝ) := (1+t)^(p-1)-(1-t)^(p-1)
    have hS : S (x/(1-m))≤S (x/m) := pair_difference_mono hpow ht hn hxk
    have hS0 : 0≤S (x/m) := by
      apply sub_nonneg.mpr
      exact Real.rpow_le_rpow (by linarith only [hn.2]) (by linarith only [hn.1]) hpow
    have hrN : (m+x)^(p-1)-(m-x)^(p-1)=m^(p-1)*S (x/m) := by
      rw [show m+x=m*(1+x/m) by field_simp,show m-x=m*(1-x/m) by field_simp,
        Real.mul_rpow hm.le (by linarith only [hn.1]),Real.mul_rpow hm.le (by linarith only [hn.2])]
      ring
    have hrD : (1-m+x)^(p-1)-(1-m-x)^(p-1)=(1-m)^(p-1)*S (x/(1-m)) := by
      rw [show 1-m+x=(1-m)*(1+x/(1-m)) by field_simp,
          show 1-m-x=(1-m)*(1-x/(1-m)) by field_simp,
          Real.mul_rpow hm'.le (by linarith only [ht.1]),Real.mul_rpow hm'.le (by linarith only [ht.2])]
      ring
    have hrat : (1-m)/D x ≤ m/N x := by
      apply (div_le_div_iff₀ hD hN).mpr
      have h := mul_le_mul_of_nonneg_left hratio hm.le
      field_simp at h
      simpa only [mul_comm] using h
    have hnon : 0≤(1-m)/D x := div_nonneg hm'.le hD.le
    have hpowL := Real.rpow_le_rpow hnon hrat hpow
    have hmain : ((1-m)/D x)^(p-1)*S (x/(1-m)) ≤
        (m/N x)^(p-1)*S (x/m) := by
      exact (mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg hnon _)).trans
        (mul_le_mul_of_nonneg_right hpowL hS0)
    unfold der
    apply sub_nonpos.mpr
    rw [hrN,hrD]
    simpa only [Real.div_rpow hm'.le hD.le,Real.div_rpow hm.le hN.le,
      div_mul_eq_mul_div] using hmain
  have result := hanti (show (0:ℝ)∈Icc 0 (m-a) from ⟨le_rfl,hua⟩)
    (show u∈Icc 0 (m-a) from ⟨hu,hu'⟩) hu
  simpa [F,D,N] using result


end HlawkaSchatten.Threshold

open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

/-- If the second derivative cannot switch from negative back to positive and
the first derivative at the right endpoint is nonnegative, the endpoint values
bound the function throughout the interval. -/
theorem le_max_endpoints_of_one_crossing {a b : ℝ} (f first second : ℝ → ℝ)
    (hcont : ContinuousOn f (Icc a b)) (hfirst : ContinuousOn first (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (first x) x)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt first (second x) x)
    (hmark : 0 ≤ first b)
    (hcross : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x < y → second x < 0 → second y ≤ 0)
    {t : ℝ} (ht : t ∈ Icc a b) :
    f t ≤ max (f a) (f b) := by
  by_contra! h
  have hleft : f a<f t := (le_max_left _ _).trans_lt h
  have hright : f b<f t := (le_max_right _ _).trans_lt h
  have hat : a<t := lt_of_le_of_ne ht.1 (fun e => by simp [e] at hleft)
  have htb : t<b := lt_of_le_of_ne ht.2 (fun e => by simp [e] at hright)
  obtain ⟨u,hu,hu'⟩ := exists_deriv_eq_slope f hat
    (hcont.mono (Icc_subset_Icc le_rfl ht.2))
    (fun x hx => (hf x ⟨hx.1,hx.2.trans htb⟩).differentiableAt.differentiableWithinAt)
  obtain ⟨v,hv,hv'⟩ := exists_deriv_eq_slope f htb
    (hcont.mono (Icc_subset_Icc ht.1 le_rfl))
    (fun x hx => (hf x ⟨hat.trans hx.1,hx.2⟩).differentiableAt.differentiableWithinAt)
  have huAB : u∈Ioo a b := ⟨hu.1,hu.2.trans htb⟩
  have hvAB : v∈Ioo a b := ⟨hat.trans hv.1,hv.2⟩
  rw [(hf u huAB).deriv] at hu'
  rw [(hf v hvAB).deriv] at hv'
  have hFu : 0<first u := hu'.symm ▸ div_pos (sub_pos.mpr hleft) (sub_pos.mpr hat)
  have hFv : first v<0 := hv'.symm ▸ div_neg_of_neg_of_pos (sub_neg.mpr hright) (sub_pos.mpr htb)
  have huv : u<v := hu.2.trans hv.1
  obtain ⟨x,hx,hx'⟩ := exists_deriv_eq_slope first huv
    (hfirst.mono (Icc_subset_Icc huAB.1.le hvAB.2.le))
    (fun z hz => (hd z ⟨huAB.1.trans hz.1,hz.2.trans hvAB.2⟩).differentiableAt.differentiableWithinAt)
  obtain ⟨y,hy,hy'⟩ := exists_deriv_eq_slope first hv.2
    (hfirst.mono (Icc_subset_Icc hvAB.1.le le_rfl))
    (fun z hz => (hd z ⟨hvAB.1.trans hz.1,hz.2⟩).differentiableAt.differentiableWithinAt)
  have hxAB : x∈Ioo a b := ⟨huAB.1.trans hx.1,hx.2.trans hvAB.2⟩
  have hyAB : y∈Ioo a b := ⟨hvAB.1.trans hy.1,hy.2⟩
  rw [(hd x hxAB).deriv] at hx'
  rw [(hd y hyAB).deriv] at hy'
  have hneg : second x<0 := hx'.symm ▸
    div_neg_of_neg_of_pos (sub_neg.mpr (hFv.trans hFu)) (sub_pos.mpr huv)
  have hpos : 0<second y := hy'.symm ▸
    div_pos (sub_pos.mpr (hFv.trans_le hmark)) (sub_pos.mpr hv.2)
  exact (hcross x hxAB y hyAB (hx.2.trans hy.1) hneg).not_gt hpos


end HlawkaSchatten.Threshold

open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 6000000

private noncomputable def affinePairSum (p a b u v t : ℝ) : ℝ :=
  (a+u*t)^p+2*(b+v*t)^p

private noncomputable def affinePairFirst (p a b u v t : ℝ) : ℝ :=
  u*(a+u*t)^(p-1)+2*v*(b+v*t)^(p-1)

private noncomputable def affinePairNorm (p a b u v t : ℝ) : ℝ :=
  (affinePairSum p a b u v t)^(1/p)

private noncomputable def affinePairSlope (p a b u v t : ℝ) : ℝ :=
  affinePairFirst p a b u v t*(affinePairSum p a b u v t)^(1/p-1)

private theorem affinePairSum_deriv {p : ℝ} (hp : 1<p) (a b u v t : ℝ) :
    HasDerivAt (affinePairSum p a b u v) (p*affinePairFirst p a b u v t) t := by
  have hu := (Real.hasDerivAt_rpow_const (p:=p) (x:=a+u*t) (Or.inr hp.le)).comp t
    (((hasDerivAt_id t).const_mul u).const_add a)
  have hv := (Real.hasDerivAt_rpow_const (p:=p) (x:=b+v*t) (Or.inr hp.le)).comp t
    (((hasDerivAt_id t).const_mul v).const_add b)
  convert hu.add (hv.const_mul 2) using 1 <;> try rfl
  unfold affinePairFirst
  ring

private theorem affinePairFirst_deriv {p : ℝ} (hp : 2<p) (a b u v t : ℝ) :
    HasDerivAt (affinePairFirst p a b u v)
      ((p-1)*(u^2*(a+u*t)^(p-2)+2*v^2*(b+v*t)^(p-2))) t := by
  have h := (show 1≤p-1 by linarith only [hp])
  have hu := (Real.hasDerivAt_rpow_const (p:=p-1) (x:=a+u*t) (Or.inr h)).comp t
    (((hasDerivAt_id t).const_mul u).const_add a)
  have hv := (Real.hasDerivAt_rpow_const (p:=p-1) (x:=b+v*t) (Or.inr h)).comp t
    (((hasDerivAt_id t).const_mul v).const_add b)
  convert (hu.const_mul u).add (hv.const_mul (2*v)) using 1 <;> try rfl
  rw [show p-1-1=p-2 by ring]
  ring

private theorem affinePairNorm_deriv {p a b u v t : ℝ} (hp : 1<p)
    (hs : 0<affinePairSum p a b u v t) :
    HasDerivAt (affinePairNorm p a b u v) (affinePairSlope p a b u v t) t := by
  have hp0 : 0<p := zero_lt_one.trans hp
  have H := (Real.hasDerivAt_rpow_const (p:=1/p) (Or.inl hs.ne')).comp t
    (affinePairSum_deriv hp a b u v t)
  convert H using 1 <;> try rfl
  unfold affinePairSlope
  field_simp

private theorem affinePairSlope_deriv {p a b u v t : ℝ} (hp : 2<p)
    (hu : 0<a+u*t) (hv : 0<b+v*t) :
    HasDerivAt (affinePairSlope p a b u v)
      (2*(p-1)*(u*(b+v*t)-v*(a+u*t))^2*(a+u*t)^(p-2)*(b+v*t)^(p-2)/
        (affinePairNorm p a b u v t)^(2*p-1)) t := by
  let U := a+u*t
  let V := b+v*t
  let S := affinePairSum p a b u v t
  let T := affinePairFirst p a b u v t
  let H := u^2*U^(p-2)+2*v^2*V^(p-2)
  have hu' : 0<U := hu
  have hv' : 0<V := hv
  have hS : 0<S := by
    change 0<U^p+2*V^p
    positivity
  have hp0 : 0<p := by linarith only [hp]
  have hup : U^p=U^(p-2)*U^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_add hu']
    congr 1
    push_cast
    ring
  have hvp : V^p=V^(p-2)*V^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_add hv']
    congr 1
    push_cast
    ring
  have hu1 : U^(p-1)=U^(p-2)*U := by
    rw [← Real.rpow_add_one hu'.ne',show p-2+1=p-1 by ring]
  have hv1 : V^(p-1)=V^(p-2)*V := by
    rw [← Real.rpow_add_one hv'.ne',show p-2+1=p-1 by ring]
  have hcross : H*S-T^2=2*(u*V-v*U)^2*U^(p-2)*V^(p-2) := by
    change H*(U^p+2*V^p)-(u*U^(p-1)+2*v*V^(p-1))^2=_
    rw [hup,hvp,hu1,hv1]
    unfold H
    ring
  have hSS : S^(1/p-1)=S^(1/p-2)*S := by
    rw [← Real.rpow_add_one hS.ne',show 1/p-2+1=1/p-1 by ring]
  have hpow : S^(1/p-2)=((affinePairNorm p a b u v t)^(2*p-1))⁻¹ := by
    change S^(1/p-2)=((S^(1/p))^(2*p-1))⁻¹
    rw [← Real.rpow_mul hS.le,← Real.rpow_neg hS.le]
    congr 1
    field_simp
    <;> ring
  have h0 := affinePairFirst_deriv hp a b u v t
  have h1 := (Real.hasDerivAt_rpow_const (p:=1/p-1) (Or.inl hS.ne')).comp t
    (affinePairSum_deriv (show 1<p by linarith only [hp]) a b u v t)
  have hh := h0.mul h1
  have hout : HasDerivAt (affinePairSlope p a b u v)
      ((p-1)*S^(1/p-2)*(H*S-T^2)) t := by
    convert hh using 1 <;> try rfl
    change _ = (p-1)*H*S^(1/p-1)+T*((1/p-1)*S^(1/p-1-1)*(p*T))
    rw [show 1/p-1-1=1/p-2 by ring,hSS]
    field_simp
    <;> ring
  rw [hcross,hpow] at hout
  convert hout using 1 <;> try rfl
  change _ / _ = _
  rw [div_eq_mul_inv]
  ring

private noncomputable def normalizedPairRatio (p z : ℝ) : ℝ :=
  (z^p+2)/((2:ℝ)^p+2*(1+z)^p)

private theorem normalizedPairRatio_antitone {p : ℝ} (hp : 1<p) :
    AntitoneOn (normalizedPairRatio p) (Icc 0 1) := by
  have hp0 : 0<p := zero_lt_one.trans hp
  let N (z : ℝ) := z^p+2
  let D (z : ℝ) := (2:ℝ)^p+2*(1+z)^p
  let f' (z : ℝ) := (p*z^(p-1)*D z-N z*(2*p*(1+z)^(p-1)))/(D z)^2
  have hD (z : ℝ) (hz : z∈Icc 0 1) : 0<D z := by
    dsimp [D]
    have h : 0≤1+z := by linarith only [hz.1]
    positivity
  have hder (z : ℝ) (hz : z∈Icc 0 1) :
      HasDerivAt (normalizedPairRatio p) (f' z) z := by
    have hu := (Real.hasDerivAt_rpow_const (p:=p) (x:=z) (Or.inr hp.le)).add_const 2
    have hv := ((Real.hasDerivAt_rpow_const (p:=p) (x:=1+z) (Or.inr hp.le)).comp z
      ((hasDerivAt_id z).const_add 1)).const_mul 2 |>.const_add ((2:ℝ)^p)
    have H := hu.div hv (hD z hz).ne'
    convert H using 1 <;> try rfl
    simp only [f',N,D,Function.comp_apply,mul_one]
    ring
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun z hz => (hder z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hder z (interior_subset hz)).hasDerivWithinAt)
  intro z hz
  have hz : z∈Icc (0:ℝ) 1 := interior_subset hz
  unfold f'
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  have h1z : 0≤1+z := by linarith only [hz.1]
  have hz2 : 0≤2*z := mul_nonneg (by norm_num) hz.1
  have hp1 : 0≤p-1 := sub_nonneg.mpr hp.le
  have hzP : z^(p-1)≤1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hz.1 hz.2 hp1
  have hzQ := Real.rpow_le_rpow hz2 (show 2*z≤1+z by linarith only [hz.2]) hp1
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hz.1] at hzQ
  have h2 : (2:ℝ)^p=(2:ℝ)^(p-1)*2 := by
    rw [← Real.rpow_add_one (by norm_num : (2:ℝ)≠0),sub_add_cancel]
  have h1 : (1+z)^p=(1+z)^(p-1)*(1+z) := by
    rw [← Real.rpow_add_one (by linarith only [hz.1] : 1+z≠0),sub_add_cancel]
  have h0 : z^p=z^(p-1)*z := by
    rw [← Real.rpow_add_one' hz.1 (by linarith only [hp] : p-1+1≠0),sub_add_cancel]
  have hZ := mul_le_mul_of_nonneg_right hzP (Real.rpow_nonneg h1z (p-1))
  have H := mul_nonneg hp0.le (sub_nonneg.mpr hzQ)
  have J := mul_nonneg hp0.le (sub_nonneg.mpr hZ)
  unfold D N
  rw [h2,h1,h0]
  nlinarith only [H,J]

private noncomputable def positiveN (p a : ℝ) : ℝ :=
  affinePairNorm p 0 (1/2) 1 (-1/2) a

private noncomputable def positiveP (p a : ℝ) : ℝ :=
  affinePairNorm p 1 (1/2) (-1) (1/2) a

private theorem positiveNP_ratio_antitone {p : ℝ} (hp : 1<p) :
    AntitoneOn (fun a => positiveN p a/positiveP p a) (Icc 0 (1/3)) := by
  have hp0 : 0<p := zero_lt_one.trans hp
  let z (a : ℝ) := 2*a/(1-a)
  have hz (a : ℝ) (ha : a∈Icc 0 (1/3)) : z a∈Icc 0 1 := by
    have h : 0<1-a := by linarith only [ha.2]
    exact ⟨div_nonneg (by linarith only [ha.1]) h.le,
      (div_le_one h).mpr (by linarith only [ha.2])⟩
  have hstep (a : ℝ) (ha : a∈Icc 0 (1/3)) :
      positiveN p a/positiveP p a=(normalizedPairRatio p (z a))^(1/p) := by
    let scale := (1-a)/2
    have hscale : 0<scale := by dsimp [scale]; linarith only [ha.2]
    have hx : 0≤z a := (hz a ha).1
    have hu : scale*z a=a := by
      dsimp [scale,z]
      field_simp [show 1-a≠0 by linarith only [ha.2]]
    have hv : scale*(1+z a)=(1+a)/2 := by
      dsimp [scale,z]
      field_simp [show 1-a≠0 by linarith only [ha.2]]
      ring
    have hN : positiveN p a=positiveTripleNorm p a scale scale := by
      unfold positiveN affinePairNorm affinePairSum positiveTripleNorm
      rw [zero_add,one_mul,show 1/2+(-1/2)*a=scale by dsimp [scale]; ring]
      congr 1
      ring
    have hP : positiveP p a=positiveTripleNorm p (1-a) ((1+a)/2) ((1+a)/2) := by
      unfold positiveP affinePairNorm affinePairSum positiveTripleNorm
      rw [show 1+(-1)*a=1-a by ring,show (1:ℝ)/2+(1/2)*a=(1+a)/2 by ring]
      congr 1
      ring
    have hsN : positiveN p a=scale*positiveTripleNorm p (z a) 1 1 := by
      have hs := positiveTripleNorm_scale (p:=p) hp0 hx zero_le_one zero_le_one hscale.le
      simpa only [hN,hu,mul_one] using hs
    have hsP : positiveP p a=scale*positiveTripleNorm p 2 (1+z a) (1+z a) := by
      have h2 : scale*2=1-a := by dsimp [scale]; ring
      have hs := positiveTripleNorm_scale (p:=p) hp0 (by norm_num : (0:ℝ)≤2)
        (by positivity : 0≤1+z a) (by positivity : 0≤1+z a) hscale.le
      simpa only [hP,h2,hv] using hs
    rw [hsN,hsP,mul_div_mul_left _ _ hscale.ne']
    unfold positiveTripleNorm normalizedPairRatio
    rw [Real.one_rpow,← Real.div_rpow (by positivity) (by positivity)]
    congr 2 <;> ring
  intro a ha b hb hab
  have hzmon : z a≤z b := by
    unfold z
    rw [div_le_div_iff₀ (by linarith only [ha.2]) (by linarith only [hb.2])]
    nlinarith only [hab]
  change positiveN p b/positiveP p b ≤ positiveN p a/positiveP p a
  rw [hstep a ha,hstep b hb]
  apply Real.rpow_le_rpow _ (normalizedPairRatio_antitone hp (hz a ha) (hz b hb) hzmon)
    (one_div_nonneg.mpr hp0.le)
  unfold normalizedPairRatio
  have hz₀ := (hz b hb).1
  positivity

private noncomputable def positiveNorthCurvature (p a : ℝ) : ℝ :=
  ((p-1)/2)*a^(p-2)*((1-a)/2)^(p-2)/(positiveN p a)^(2*p-1)

private noncomputable def positivePairCurvature (p a : ℝ) : ℝ :=
  2*(p-1)*(1-a)^(p-2)*((1+a)/2)^(p-2)/(positiveP p a)^(2*p-1)

private noncomputable def curvatureRatio (p a : ℝ) : ℝ :=
  4*((1+a)/a)^(p-2)*(positiveN p a/positiveP p a)^(2*p-1)

private theorem positiveN_pos {p a : ℝ} (ha : a∈Icc (0:ℝ) (1/3)) :
    0<positiveN p a := by
  have hs : 0<1/2+(-1/2)*a := by linarith only [ha.2]
  have hb : 0≤0+(1:ℝ)*a := by linarith only [ha.1]
  unfold positiveN affinePairNorm affinePairSum
  positivity

private theorem positiveP_pos {p a : ℝ} (ha : a∈Icc (0:ℝ) (1/3)) :
    0<positiveP p a := by
  have hs : 0<1/2+(1/2)*a := by linarith only [ha.1]
  have hb : 0<1+(-1:ℝ)*a := by linarith only [ha.2]
  unfold positiveP affinePairNorm affinePairSum
  positivity

private theorem curvatureRatio_antitone {p : ℝ} (hp : 2<p) :
    AntitoneOn (curvatureRatio p) (Ioo 0 (1/3)) := by
  intro a ha b hb hab
  have ha' : a∈Icc (0:ℝ) (1/3) := ⟨ha.1.le,ha.2.le⟩
  have hb' : b∈Icc (0:ℝ) (1/3) := ⟨hb.1.le,hb.2.le⟩
  have he (x : ℝ) (hx : 0<x) : (1+x)/x=1+1/x := by field_simp; ring
  have hratio : (1+b)/b≤(1+a)/a := by
    rw [he a ha.1,he b hb.1]
    exact add_le_add (le_refl (1:ℝ)) (one_div_le_one_div_of_le ha.1 hab)
  have hbase (x : ℝ) (hx : 0<x) : 0≤(1+x)/x := div_nonneg (by linarith) hx.le
  have h₁ := Real.rpow_le_rpow (hbase b hb.1) hratio
    (sub_nonneg.mpr hp.le)
  have h₂ := Real.rpow_le_rpow (div_nonneg (positiveN_pos (p:=p) hb').le
    (positiveP_pos (p:=p) hb').le)
    (positiveNP_ratio_antitone (p:=p) (by linarith only [hp]) ha' hb' hab)
    (show 0≤2*p-1 by linarith only [hp])
  unfold curvatureRatio
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left h₁ (by norm_num)
  · exact h₂
  · exact Real.rpow_nonneg (div_nonneg (positiveN_pos (p:=p) hb').le
      (positiveP_pos (p:=p) hb').le) _
  · exact mul_nonneg (by norm_num) (Real.rpow_nonneg (hbase a ha.1) _)

private theorem curvature_ratio_eq {p a : ℝ} (hp : 2<p)
    (ha : a∈Ioo (0:ℝ) (1/3)) :
    positivePairCurvature p a=curvatureRatio p a*positiveNorthCurvature p a := by
  have ha' : a∈Icc (0:ℝ) (1/3) := ⟨ha.1.le,ha.2.le⟩
  have hN := positiveN_pos (p:=p) ha'
  have hP := positiveP_pos (p:=p) ha'
  have h1 : 0<1-a := by linarith only [ha.2]
  have h2 : 0<1+a := by linarith only [ha.1]
  unfold positivePairCurvature positiveNorthCurvature curvatureRatio
  rw [Real.div_rpow h2.le ha.1.le,Real.div_rpow hN.le hP.le,
      Real.div_rpow h1.le (by norm_num),Real.div_rpow h2.le (by norm_num)]
  field_simp [(Real.rpow_pos_of_pos hN (2*p-1)).ne',
    (Real.rpow_pos_of_pos hP (2*p-1)).ne',
    (Real.rpow_pos_of_pos ha.1 (p-2)).ne',
    (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (p-2)).ne']
  <;> ring

private theorem positive_diagonal_max {p a : ℝ} (hp : 2<p)
    (ha : a∈Icc (0:ℝ) (1/3)) :
    positiveP p a-positiveN p a ≤
      max (positiveP p 0-positiveN p 0) (positiveP p (1/3)-positiveN p (1/3)) := by
  let f (x : ℝ) := positiveP p x-positiveN p x
  let df (x : ℝ) := affinePairSlope p 1 (1/2) (-1) (1/2) x -
    affinePairSlope p 0 (1/2) 1 (-1/2) x
  let ddf (x : ℝ) := positivePairCurvature p x-positiveNorthCurvature p x
  have hp1 : 1<p := by linarith only [hp]
  have hsP (x : ℝ) (hx : x∈Icc (0:ℝ) (1/3)) :
      0<affinePairSum p 1 (1/2) (-1) (1/2) x := by
    have h1 : 0<1+(-1:ℝ)*x := by linarith only [hx.2]
    have h2 : 0<1/2+(1/2)*x := by linarith only [hx.1]
    unfold affinePairSum
    positivity
  have hsN (x : ℝ) (hx : x∈Icc (0:ℝ) (1/3)) :
      0<affinePairSum p 0 (1/2) 1 (-1/2) x := by
    have h1 : 0≤0+(1:ℝ)*x := by linarith only [hx.1]
    have h2 : 0<1/2+(-1/2)*x := by linarith only [hx.2]
    unfold affinePairSum
    positivity
  have hF (x : ℝ) (hx : x∈Icc (0:ℝ) (1/3)) : HasDerivAt f (df x) x :=
    (affinePairNorm_deriv hp1 (hsP x hx)).sub (affinePairNorm_deriv hp1 (hsN x hx))
  have hC (x : ℝ) (hx : x∈Ioo (0:ℝ) (1/3)) : HasDerivAt df (ddf x) x := by
    have FP := affinePairSlope_deriv (p:=p) (a:=1) (b:=1/2) (u:=-1) (v:=1/2) (t:=x)
      hp (by linarith only [hx.2]) (by linarith only [hx.1])
    have FN := affinePairSlope_deriv (p:=p) (a:=0) (b:=1/2) (u:=1) (v:=-1/2) (t:=x)
      hp (by linarith only [hx.1]) (by linarith only [hx.2])
    have hP :
        (-1)*(1/2+(1/2)*x)-(1/2)*(1+(-1)*x)=(-1:ℝ) := by ring
    have hN :
        (1:ℝ)*(1/2+(-1/2)*x)-(-1/2)*(0+1*x)=1/2 := by ring
    rw [hP,show 1+(-1:ℝ)*x=1-x by ring,show 1/2+(1/2:ℝ)*x=(1+x)/2 by ring] at FP
    rw [hN,show 0+(1:ℝ)*x=x by ring,show 1/2+(-1/2:ℝ)*x=(1-x)/2 by ring] at FN
    convert FP.sub FN using 1 <;> try rfl
    unfold ddf positivePairCurvature positiveNorthCurvature positiveN positiveP
    ring
  have hSlope {a b u v x : ℝ} (hs : 0<affinePairSum p a b u v x) :
      ContinuousAt (affinePairSlope p a b u v) x := by
    exact (affinePairFirst_deriv hp a b u v x).continuousAt.mul
      (((Real.hasDerivAt_rpow_const (p:=1/p-1) (Or.inl hs.ne')).comp x
        (affinePairSum_deriv hp1 a b u v x)).continuousAt)
  have hmark : 0≤df (1/3) := by
    unfold df affinePairSlope affinePairFirst
    norm_num
    <;> ring
  apply le_max_endpoints_of_one_crossing f df ddf
    (fun x hx => (hF _ hx).continuousAt.continuousWithinAt)
    (fun x hx => ((hSlope (hsP x hx)).sub (hSlope (hsN x hx))).continuousWithinAt)
    (fun x hx => hF x ⟨hx.1.le,hx.2.le⟩) hC hmark _ ha
  intro x hx y hy hxy hneg
  unfold ddf at hneg ⊢
  rw [curvature_ratio_eq hp hx,← sub_one_mul] at hneg
  rw [curvature_ratio_eq hp hy,← sub_one_mul]
  have hpos (t : ℝ) (ht : t∈Ioo (0:ℝ) (1/3)) : 0<positiveNorthCurvature p t := by
    have h : 0<(1-t)/2 := by linarith only [ht.2]
    have h' : 0<(p-1)/2 := by linarith only [hp]
    have ht₀ := ht.1
    have hN := positiveN_pos (p:=p) ⟨ht.1.le,ht.2.le⟩
    unfold positiveNorthCurvature
    positivity
  have hxR := (neg_of_mul_neg_left hneg (hpos x hx).le).le
  have hyR := (curvatureRatio_antitone hp hx hy hxy.le).trans (sub_nonpos.mp hxR)
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hyR) (hpos y hy).le

private theorem repeated_power_norm {n t p : ℝ} (hn : 0≤n) (ht : 0≤t) (hp : 0<p) :
    (n*t^p)^(1/p)=t*n^(1/p) := by
  rw [Real.mul_rpow hn (Real.rpow_nonneg ht _),← Real.rpow_mul ht,
    mul_one_div_cancel hp.ne',Real.rpow_one,mul_comm]

theorem positive_diagonal_bound {p a : ℝ} (hp : (27/10:ℝ)≤p) (hp4 : p≤4)
    (ha : a∈Icc (0:ℝ) (1/3)) :
    positiveTripleNorm p (1-a) ((1+a)/2) ((1+a)/2) -
      positiveTripleNorm p a ((1-a)/2) ((1-a)/2) ≤ (3:ℝ)^(1/p)/3 := by
  have hp0 : 0<p := by linarith only [hp]
  have hM := positive_diagonal_max (p:=p) (by linarith only [hp]) ha
  have h0 : positiveP p 0-positiveN p 0 ≤ (3:ℝ)^(1/p)/3 := by
    have hB := positive_scalar_boundary hp hp4
    unfold positiveP positiveN affinePairNorm affinePairSum
    simp only [mul_zero,add_zero,Real.one_rpow,Real.zero_rpow hp0.ne',zero_add]
    rw [repeated_power_norm (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤1/2) hp0]
    have h2 : (2:ℝ)*(1/2:ℝ)^p=2^(1-p) := by
      rw [Real.div_rpow zero_le_one (by norm_num),Real.one_rpow,
        Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one,mul_one_div]
    rw [h2]
    have hB2 : (2:ℝ)^(1/p-1)=1/2*(2:ℝ)^(1/p) := by
      rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one]
      ring
    have hB3 : (3:ℝ)^(1/p-1)=(3:ℝ)^(1/p)/3 := by
      rw [Real.rpow_sub (by norm_num : (0:ℝ)<3),Real.rpow_one]
    rw [hB2,hB3] at hB
    linarith only [hB]
  have h13 : positiveP p (1/3)-positiveN p (1/3) ≤ (3:ℝ)^(1/p)/3 := by
    have hN : affinePairSum p 0 (1/2) 1 (-1/2) (1/3)=3*(1/3:ℝ)^p := by
      unfold affinePairSum
      norm_num
      <;> ring
    have hP : affinePairSum p 1 (1/2) (-1) (1/2) (1/3)=3*(2/3:ℝ)^p := by
      unfold affinePairSum
      norm_num
      <;> ring
    unfold positiveP positiveN affinePairNorm
    rw [hN,hP,repeated_power_norm (by norm_num) (by norm_num) hp0,
      repeated_power_norm (by norm_num) (by norm_num) hp0]
    ring_nf
    exact le_rfl
  have h := hM.trans (max_le h0 h13)
  unfold positiveP positiveN affinePairNorm affinePairSum at h
  rw [show 1+(-1:ℝ)*a=1-a by ring,show 1/2+(1/2:ℝ)*a=(1+a)/2 by ring,
    show 0+(1:ℝ)*a=a by ring,show 1/2+(-1/2:ℝ)*a=(1-a)/2 by ring] at h
  unfold positiveTripleNorm
  rw [show (1-a)^p+2*((1+a)/2)^p =
    (1-a)^p+((1+a)/2)^p+((1+a)/2)^p by ring,
    show a^p+2*((1-a)/2)^p = a^p+((1-a)/2)^p+((1-a)/2)^p by ring] at h
  exact h


end HlawkaSchatten.Threshold

open scoped BigOperators
open Set

namespace HlawkaSchatten.Threshold

open HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false

private noncomputable def positiveGap (p a b c : ℝ) : ℝ :=
  positiveTripleNorm p (1-a) (1-b) (1-c)-positiveTripleNorm p a b c

private theorem positive_gap_ordered {p a b c : ℝ} (hp : (27/10:ℝ)≤p) (hp4 : p≤4)
    (ha : 0≤a) (hab : a≤b) (hbc : b≤c) (hs : a+b+c=1) :
    positiveGap p a b c ≤ (3:ℝ)^(1/p)/3 := by
  let m := (b+c)/2
  let u := (c-b)/2
  have hm : 0<m := by dsimp [m]; linarith only [hs,hab,hbc]
  have hu : 0≤u := by dsimp [u]; linarith only [hbc]
  have hu' : u≤m-a := by dsimp [u,m]; linarith only [hab]
  have ham : a+2*m=1 := by dsimp [m]; linarith only [hs]
  have hAvg := positive_average_large_pair (p:=p) (by linarith only [hp])
    hp4 hm ha ham hu hu'
  have hma : m=(1-a)/2 := by linarith only [ham]
  have hb : m-u=b := by dsimp [m,u]; ring
  have hc : m+u=c := by dsimp [m,u]; ring
  have hpairs (x : ℝ) : positiveTripleNorm p x c b=positiveTripleNorm p x b c := by
    simp only [positiveTripleNorm]
    congr 1
    ring
  have hpb : 1-m+u=1-b := by linarith only [hb]
  have hpc : 1-m-u=1-c := by linarith only [hc]
  rw [hpb,hpc,hc,hb,hpairs a,hma,show (1:ℝ)-(1-a)/2=(1+a)/2 by ring] at hAvg
  exact hAvg.trans (positive_diagonal_bound hp hp4 ⟨ha,by linarith only [hab,hbc,hs]⟩)

private theorem positive_gap_normalized {p a b c : ℝ} (hp : (27/10:ℝ)≤p) (hp4 : p≤4)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hs : a+b+c=1) :
    positiveGap p a b c ≤ (3:ℝ)^(1/p)/3 := by
  rcases le_total a b with hab | hab
  · rcases le_total b c with hbc | hbc
    · exact positive_gap_ordered hp hp4 ha hab hbc hs
    · rcases le_total a c with hac | hac
      · have H := positive_gap_ordered hp hp4 ha hac hbc (by linarith only [hs])
        simpa only [positiveGap,positiveTripleNorm,add_comm,add_left_comm,add_assoc] using H
      · have H := positive_gap_ordered hp hp4 hc hac hab (by linarith only [hs])
        simpa only [positiveGap,positiveTripleNorm,add_comm,add_left_comm,add_assoc] using H
  · rcases le_total a c with hac | hac
    · have H := positive_gap_ordered hp hp4 hb hab hac (by linarith only [hs])
      simpa only [positiveGap,positiveTripleNorm,add_comm,add_left_comm,add_assoc] using H
    · rcases le_total b c with hbc | hbc
      · have H := positive_gap_ordered hp hp4 hb hbc hac (by linarith only [hs])
        simpa only [positiveGap,positiveTripleNorm,add_comm,add_left_comm,add_assoc] using H
      · have H := positive_gap_ordered hp hp4 hc hbc hab (by linarith only [hs])
        simpa only [positiveGap,positiveTripleNorm,add_comm,add_left_comm,add_assoc] using H

private theorem shift_norm_of_nonneg (p a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    lpNorm p (![a,b,c] : Fin 3 → ℝ)=positiveTripleNorm p a b c := by
  unfold lpNorm positiveTripleNorm
  rw [Fin.sum_univ_three]
  change (‖a‖^p+‖b‖^p+‖c‖^p)^(1/p)=_
  simp only [Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg hc]

theorem cyclic_positive_ordinary {p a b c : ℝ} (hp : (27/10:ℝ)≤p) (hp4 : p≤4)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    3*lpNorm p (![a+b,a+c,b+c] : Fin 3 → ℝ) ≤
      3*lpNorm p (![a,b,c] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|a+b+c| := by
  have hp0 : 0<p := by linarith only [hp]
  let S := a+b+c
  have hS : 0≤S := by positivity
  by_cases hn : S=0
  · change a+b+c=0 at hn
    have ha0 : a=0 := by linarith only [ha,hb,hc,hn]
    have hb0 : b=0 := by linarith only [ha,hb,hc,hn]
    have hc0 : c=0 := by linarith only [ha,hb,hc,hn]
    rw [ha0,hb0,hc0]
    simp only [zero_add,abs_zero,mul_zero,add_zero,le_refl]
  · have hS0 : 0<S := hS.lt_of_ne (Ne.symm hn)
    let x := a/S
    let y := b/S
    let z := c/S
    have hxy : x+y+z=1 := by
      unfold x y z
      rw [← add_div,← add_div]
      exact div_self hS0.ne'
    have hx : 0≤x := div_nonneg ha hS
    have hy : 0≤y := div_nonneg hb hS
    have hz : 0≤z := div_nonneg hc hS
    have hsumx : S*x=a := by dsimp [x]; field_simp
    have hsumy : S*y=b := by dsimp [y]; field_simp
    have hsumz : S*z=c := by dsimp [z]; field_simp
    have H := positive_gap_normalized hp hp4 hx hy hz hxy
    unfold positiveGap at H
    rw [show 1-x=y+z by linarith only [hxy],show 1-y=x+z by linarith only [hxy],
      show 1-z=x+y by linarith only [hxy]] at H
    have hpABC := shift_norm_of_nonneg p a b c ha hb hc
    have hpPS := shift_norm_of_nonneg p (a+b) (a+c) (b+c) (by positivity) (by positivity) (by positivity)
    rw [hpABC,hpPS,abs_of_nonneg hS]
    have hPs := positiveTripleNorm_scale hp0 (add_nonneg hy hz) (add_nonneg hx hz) (add_nonneg hx hy) hS
    have hNs := positiveTripleNorm_scale hp0 hx hy hz hS
    rw [show S*(y+z)=b+c by linarith only [hsumy,hsumz],
      show S*(x+z)=a+c by linarith only [hsumx,hsumz],
      show S*(x+y)=a+b by linarith only [hsumx,hsumy]] at hPs
    rw [hsumx,hsumy,hsumz] at hNs
    have hswap : positiveTripleNorm p (a+b) (a+c) (b+c)=positiveTripleNorm p (b+c) (a+c) (a+b) := by
      unfold positiveTripleNorm
      congr 1
      ring
    rw [hswap,hPs,hNs]
    nlinarith only [mul_le_mul_of_nonneg_left H hS]

private theorem sum_cyclic_norm_bound {p : ℝ} (hp : 1≤p) (a b c : ℝ) :
    (3:ℝ)^(1/p)*|a+b+c| ≤ 3*lpNorm p (![a,b,c] : Fin 3 → ℝ) := by
  let x : Fin 3 → ℝ := ![a,b,c]
  let y : Fin 3 → ℝ := ![b,c,a]
  let z : Fin 3 → ℝ := ![c,a,b]
  have hy : lpNorm p y=lpNorm p x := by
    unfold lpNorm
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    change (‖b‖^p+‖c‖^p+‖a‖^p)^(1/p)=(‖a‖^p+‖b‖^p+‖c‖^p)^(1/p)
    congr 1
    ring
  have hz : lpNorm p z=lpNorm p x := by
    unfold lpNorm
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    change (‖c‖^p+‖a‖^p+‖b‖^p)^(1/p)=(‖a‖^p+‖b‖^p+‖c‖^p)^(1/p)
    congr 1
    ring
  have hsum : x+y+z=fun _ => a+b+c := by
    funext i
    simp only [Pi.add_apply]
    fin_cases i
    · rfl
    · change b+c+a=a+b+c
      ring
    · change c+a+b=a+b+c
      ring
  have H := lpNorm_add hp (x+y) z
  rw [hsum,lpNorm_const (zero_lt_one.trans_le hp),Fintype.card_fin,Real.norm_eq_abs,hz] at H
  change _≤3*lpNorm p x
  linarith only [H, (lpNorm_add hp x y).trans (by rw [hy])]

theorem cyclic_positive_sharp {p K a b c : ℝ} (hp : (27/10:ℝ)≤p) (hp4 : p≤4)
    (hK : 1≤K) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    3*K*lpNorm p (![a+b,a+c,b+c] : Fin 3 → ℝ) ≤
      3*(2*K-1)*lpNorm p (![a,b,c] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|a+b+c| := by
  have H := mul_le_mul_of_nonneg_left (cyclic_positive_ordinary hp hp4 ha hb hc)
    (zero_le_one.trans hK)
  have Hb := sum_cyclic_norm_bound (by linarith only [hp]) a b c
  have P := mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr Hb)
  nlinarith only [H,P]


end HlawkaSchatten.Threshold

open scoped BigOperators

namespace HlawkaSchatten.Threshold

open HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false

private noncomputable def PoweredTriple (p g r s x y z : ℝ) : Prop :=
  g^(1-p)*(moment p (x+y)+moment p (x+z)+moment p (y+z)) ≤
    s^(1-p)*(moment p x+moment p y+moment p z)+r^(1-p)*moment p (x+y+z)

private theorem powered_triple_from_cyclic {p q K r s x y z : ℝ}
    (hpq : p.HolderConjugate q) (hK : 1≤K) (hr : 0<r) (hs : 0<s)
    (hc : 3*K*lpNorm p (![x+y,x+z,y+z] : Fin 3 → ℝ) ≤
      3*(2*K-1)*lpNorm p (![x,y,z] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|x+y+z|) :
    PoweredTriple p (symmetricCoefficient q K r s) r s x y z := by
  let f : Fin 4 → ℝ := ![-(x+y+z),x,y,z]
  have hz : f 0+f 1+f 2+f 3=0 := by
    change -(x+y+z)+x+y+z=0
    ring
  have H := symmetric_powered_of_cyclic_comparison hpq hK hr hs f hz hc
  rw [Fin.sum_univ_three,Fin.sum_univ_four] at H
  let g := symmetricCoefficient q K r s
  change g^(1-p)*moment p (-(x+y+z)+x)+g^(1-p)*moment p (-(x+y+z)+y)+
    g^(1-p)*moment p (-(x+y+z)+z) ≤ r^(1-p)*moment p (-(x+y+z))+
      s^(1-p)*moment p x+s^(1-p)*moment p y+s^(1-p)*moment p z at H
  rw [show -(x+y+z)+x= -(y+z) by ring,show -(x+y+z)+y= -(x+z) by ring,
    show -(x+y+z)+z= -(x+y) by ring] at H
  simp only [moment_even] at H
  change g^(1-p)*(moment p (x+y)+moment p (x+z)+moment p (y+z)) ≤
    s^(1-p)*(moment p x+moment p y+moment p z)+r^(1-p)*moment p (x+y+z)
  linarith only [H]

private theorem symmetricCoefficient_pos {q K r s : ℝ} (hK : 1≤K) (hr : 0<r) (hs : 0<s) :
    0<symmetricCoefficient q K r s := by
  have hK' : 0<K := zero_lt_one.trans_le hK
  have hμ : 0<2*K-1 := by linarith only [hK]
  unfold symmetricCoefficient
  exact div_pos (add_pos_of_pos_of_nonneg hr
    (mul_nonneg (by positivity) (Real.rpow_nonneg hμ.le _)))
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos hK' _))

private theorem powered_mixed {p q K r s a b c : ℝ} (hpq : p.HolderConjugate q) (hp : 2<p)
    (hK : 1≤K) (hr : 1/4≤r) (hhalf : r≤1/2) (hs : 0<s) (ht : r+3*s=1)
    (hSlice : ∀ t : ℝ, 0≤t → t≤2 →
      3*K*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
        3*(2*K-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t|)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    PoweredTriple p (symmetricCoefficient q K r s) r s (-a) b c := by
  let g := symmetricCoefficient q K r s
  have hr0 : 0<r := (by norm_num : (0:ℝ)<1/4).trans_le hr
  have hg : 0<g := symmetricCoefficient_pos hK hr0 hs
  have h := symmetric_mixed_of_cyclic_slice hpq hp hK hr hhalf hs ht hSlice a b c ha hb hc
  change 0≤mixedDefect p ((g/s)^(p-1)) ((g/r)^(p-1)) a b c at h
  unfold mixedDefect at h
  have H := mul_nonneg (Real.rpow_nonneg hg.le (1-p)) h
  have he (t : ℝ) (ht : 0<t) : g^(1-p)*(g/t)^(p-1)=t^(1-p) := by
    rw [Real.div_rpow hg.le ht.le,← mul_div_assoc,← Real.rpow_add hg,
      show 1-p+(p-1)=0 by ring,Real.rpow_zero,one_div,
      show 1-p= -(p-1) by ring,Real.rpow_neg ht.le]
  simp only [mul_sub,mul_add,← mul_assoc,he s hs,he r hr0] at H
  change g^(1-p)*(moment p (-a+b)+moment p (-a+c)+moment p (b+c)) ≤
    s^(1-p)*(moment p (-a)+moment p b+moment p c)+r^(1-p)*moment p (-a+b+c)
  rw [moment_even,show -a+b+c=b+c-a by ring,show -a+b=b-a by ring,
    show -a+c=c-a by ring]
  linarith only [H]

private theorem signed_triples_of_two_cases (F : ℝ → ℝ → ℝ → Prop)
    (sw₁ : ∀ x y z, F x y z ↔ F y x z)
    (sw₂ : ∀ x y z, F x y z ↔ F x z y)
    (neg : ∀ x y z, F x y z ↔ F (-x) (-y) (-z))
    (pos : ∀ x y z, 0≤x → 0≤y → 0≤z → F x y z)
    (mix : ∀ a b c, 0≤a → 0≤b → 0≤c → F (-a) b c)
    (x y z : ℝ) : F x y z := by
  have move (a b c : ℝ) : F c a b → F a b c :=
    fun h => (sw₂ a c b).mp ((sw₁ c a b).mp h)
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy <;> rcases le_or_gt 0 z with hz | hz
  · exact pos x y z hx hy hz
  · exact move x y z (by simpa only [neg_neg] using mix (-z) x y (neg_nonneg.mpr hz.le) hx hy)
  · exact (sw₁ y x z).mp
      (by simpa only [neg_neg] using mix (-y) x z (neg_nonneg.mpr hy.le) hx hz)
  · exact (neg x y z).mpr (mix x (-y) (-z) hx (neg_nonneg.mpr hy.le) (neg_nonneg.mpr hz.le))
  · simpa only [neg_neg] using mix (-x) y z (neg_nonneg.mpr hx.le) hy hz
  · exact (neg x y z).mpr ((sw₁ (-y) (-x) (-z)).mp
      (mix y (-x) (-z) hy (neg_nonneg.mpr hx.le) (neg_nonneg.mpr hz.le)))
  · exact (neg x y z).mpr (move (-x) (-y) (-z)
      (mix z (-x) (-y) hz (neg_nonneg.mpr hx.le) (neg_nonneg.mpr hy.le)))
  · exact (neg x y z).mpr (pos (-x) (-y) (-z)
      (neg_nonneg.mpr hx.le) (neg_nonneg.mpr hy.le) (neg_nonneg.mpr hz.le))

/-- All symmetric light weights are certified by comparisons on the cyclic slice. -/
theorem symmetric_sharp_budget_of_slice {p q K r s : ℝ} (hpq : p.HolderConjugate q)
    (hp : (27/10:ℝ)≤p) (hp4 : p≤4)
    (hK : 1≤K) (hr : 1/4≤r) (hhalf : r≤1/2) (hs : 0<s) (ht : r+3*s=1)
    (hSlice : ∀ t : ℝ, 0≤t → t≤2 →
      3*K*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
        3*(2*K-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t|) :
    ScalarBudget q (symmetricWeight r s) ((r+3*s*(2*K-1)^q)/K^q) := by
  let g := symmetricCoefficient q K r s
  have hr0 : 0<r := (by norm_num : (0:ℝ)<1/4).trans_le hr
  have hg : 0<g := symmetricCoefficient_pos hK hr0 hs
  have hw (i : Fin 4) : 0<symmetricWeight r s i := by
    fin_cases i
    · exact hr0
    · exact hs
    · exact hs
    · exact hs
  have hPower (x y z : ℝ) : PoweredTriple p g r s x y z := by
    refine signed_triples_of_two_cases (PoweredTriple p g r s) ?_ ?_ ?_ ?_ ?_ x y z
    · intro a b c
      simp only [PoweredTriple,add_comm,add_left_comm,add_assoc]
    · intro a b c
      simp only [PoweredTriple,add_comm,add_left_comm,add_assoc]
    · intro a b c
      simp only [PoweredTriple,← neg_add, moment_even]
    · intro a b c ha hb hc
      exact powered_triple_from_cyclic hpq hK hr0 hs
        (cyclic_positive_sharp hp hp4 hK ha hb hc)
    · intro a b c ha hb hc
      exact powered_mixed hpq (by linarith only [hp]) hK hr hhalf hs ht hSlice ha hb hc
  refine scalar_budget_of_primal_moment hpq _ (fun _ => g) hw (fun _ => hg) ?_ ?_
  · rw [Fin.sum_univ_three]
    apply le_of_eq
    change g+g+g=(r+3*s*(2*K-1)^q)/K^q
    dsimp only [g,symmetricCoefficient]
    field_simp [(Real.rpow_pos_of_pos (zero_lt_one.trans_le hK) q).ne']
    ring
  · intro f hf
    have h0 : f 0= -(f 1+f 2+f 3) := by linarith only [hf]
    have h1 : f 0+f 1= -(f 2+f 3) := by linarith only [hf]
    have h2 : f 0+f 2= -(f 1+f 3) := by linarith only [hf]
    have h3 : f 0+f 3= -(f 1+f 2) := by linarith only [hf]
    rw [Fin.sum_univ_three,Fin.sum_univ_four]
    change g^(1-p)*moment p (f 0+f 1)+g^(1-p)*moment p (f 0+f 2)+
      g^(1-p)*moment p (f 0+f 3) ≤ r^(1-p)*moment p (f 0)+
        s^(1-p)*moment p (f 1)+s^(1-p)*moment p (f 2)+s^(1-p)*moment p (f 3)
    rw [h1,h2,h3,h0]
    simp only [moment_even]
    have H := hPower (f 1) (f 2) (f 3)
    unfold PoweredTriple at H
    linarith only [H]


end HlawkaSchatten.Threshold

open scoped BigOperators
open Set

namespace HlawkaSchatten.Threshold

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle
set_option autoImplicit false
set_option exponentiation.threshold 8192
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
set_option linter.unnecessarySeqFocus false

private theorem cyclic_shift_norms (p t : ℝ) (ht : 0≤t) :
    (lpNorm p (![-t,1,1] : Fin 3 → ℝ)=cyclicA p t) ∧
      (lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ)=cyclicB p t) := by
  constructor
  · unfold lpNorm cyclicA
    rw [Fin.sum_univ_three]
    change (‖-t‖^p+‖(1:ℝ)‖^p+‖(1:ℝ)‖^p)^(1/p)=_
    simp only [Real.norm_eq_abs,abs_neg,abs_of_nonneg ht,abs_one,Real.one_rpow]
    congr 1
    ring
  · unfold lpNorm cyclicB
    rw [Fin.sum_univ_three]
    change (‖1-t‖^p+‖1-t‖^p+‖(2:ℝ)‖^p)^(1/p)=_
    simp only [Real.norm_eq_abs,show |(2:ℝ)|=2 by norm_num]
    congr 1
    ring

theorem cyclic_slice_from_half {p t : ℝ} (hp : 1<p) (ht : t∈Icc (1/2) 2) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  have ht0 : 0≤t := (by norm_num : (0:ℝ)≤1/2).trans ht.1
  have hden := cyclic_denominator_pos hp ht0
  have hR := cyclicRatio_le_constant hp ht
  unfold cyclicRatio at hR
  have H := (div_le_iff₀ hden).mp hR
  obtain ⟨hA,hB⟩ := cyclic_shift_norms p t ht0
  rw [hA,hB]
  nlinarith only [H]

private theorem cyclic_at_one {p : ℝ} (hp : 1<p) :
    cyclicRatio p 1 = (3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1)) := by
  have hp0 : 0<p := zero_lt_one.trans hp
  have hC : 1<(3:ℝ)^(1/p) := by
    have h := Real.rpow_lt_rpow (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<3)
      (one_div_pos.mpr hp0)
    simpa only [Real.one_rpow] using h
  have hB : cyclicB p 1=2 := by
    unfold cyclicB
    simp only [sub_self,abs_zero,Real.zero_rpow hp0.ne',mul_zero,zero_add,
      ← Real.rpow_mul (by norm_num : 0≤(2:ℝ)),mul_one_div_cancel hp0.ne',Real.rpow_one]
  have hA : cyclicA p 1=(3:ℝ)^(1/p) := by norm_num [cyclicA,Real.one_rpow]
  unfold cyclicRatio
  rw [hA,hB]
  norm_num only [sub_self,abs_one,show 2-(1:ℝ)=1 by norm_num,mul_one,abs_one]
  field_simp [show (3:ℝ)^(1/p)-1≠0 by linarith only [hC]]
  <;> ring

private theorem lower_constant_from_root_upper {p K U : ℝ} (hp : 1<p)
    (hU : 1<U) (hRoot : (3:ℝ)^(1/p)≤U)
    (hK : K≤max 1 (U/(3*(U-1)))) :
    K≤cyclicConstant p := by
  apply hK.trans
  apply max_le (one_le_cyclicConstant hp)
  have hR := cyclicRatio_le_constant hp (t:=1) (by norm_num)
  rw [cyclic_at_one hp] at hR
  have hC : 1<(3:ℝ)^(1/p) := by
    have h := Real.rpow_lt_rpow (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<3)
      (one_div_pos.mpr (zero_lt_one.trans hp))
    simpa only [Real.one_rpow] using h
  exact ((div_le_div_iff₀ (by linarith only [hU] : 0<3*(U-1))
      (by linarith only [hC] : 0<3*((3:ℝ)^(1/p)-1))).mpr
        (by nlinarith only [hRoot])).trans hR

private theorem cyclicB_factored {p t : ℝ} (hp : 0<p) (ht : t≤1) :
    cyclicB p t=2*(1+2*((1-t)/2)^p)^(1/p) := by
  have ht' : 0≤1-t := sub_nonneg.mpr ht
  have h2 : 0<(2:ℝ)^p := Real.rpow_pos_of_pos (by norm_num) _
  have he : 2*|1-t|^p+2^p=2^p*(1+2*((1-t)/2)^p) := by
    rw [abs_of_nonneg ht',Real.div_rpow ht' (by norm_num)]
    field_simp [h2.ne']
    <;> ring
  unfold cyclicB
  rw [he,Real.mul_rpow h2.le (by positivity),← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
    mul_one_div_cancel hp.ne',Real.rpow_one]

private theorem small_cyclic_from_supports
    {p t pl pu tl tu A B CL CU K L U : ℝ}
    (hpl : 1<pl) (hpp : pl≤p) (hpu : p≤pu)
    (htl : 0≤tl) (htt : tl≤t) (htu : t≤tu) (htmax : tu≤1/2)
    (hA : A≤(L+2)^(1/pu)) (hL : L≤tl^pu) (hL0 : 0≤L)
    (hB : 2*(1+2*U)^(1/pl)≤B) (hU : ((1-tl)/2)^pl≤U)
    (hCL : CL≤(3:ℝ)^(1/pu)) (hCU : (3:ℝ)^(1/pl)≤CU) (hCU1 : 1<CU)
    (hK0 : 1≤K) (hK1 : K≤max 1 (CU/(3*(CU-1))))
    (hfinish : K*B ≤ (2*K-1)*A+CL*(2-tu)/3) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  have hp : 1<p := hpl.trans_le hpp
  have hp0 : 0<p := zero_lt_one.trans hp
  have hpl0 : 0<pl := zero_lt_one.trans hpl
  have ht0 : 0≤t := htl.trans htt
  have ht1 : t≤1 := htu.trans (htmax.trans (by norm_num))
  have hU0 : 0≤U := (Real.rpow_nonneg (by linarith only [htl,htt,ht1]) _).trans hU
  have h₁ : L≤t^p := by
    exact hL.trans ((Real.rpow_le_rpow_of_exponent_ge' htl
      (htt.trans ht1) hp0.le hpu).trans (Real.rpow_le_rpow htl htt hp0.le))
  have h₂ : A≤cyclicA p t := by
    unfold cyclicA
    exact hA.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hL0])
      (one_div_le_one_div_of_le hp0 hpu)).trans
      (Real.rpow_le_rpow (by positivity) (add_le_add h₁ (le_refl (2:ℝ)))
        (one_div_nonneg.mpr hp0.le)))
  have hs0 : 0≤(1-t)/2 := by linarith only [ht1]
  have hs1 : (1-tl)/2≤1 := by linarith only [htl]
  have h₃ : ((1-t)/2)^p≤U := by
    have H := Real.rpow_le_rpow hs0 (show (1-t)/2≤(1-tl)/2 by linarith only [htt]) hp0.le
    exact H.trans ((Real.rpow_le_rpow_of_exponent_ge' (by linarith only [htl,htt,ht1])
      hs1 hpl0.le hpp).trans hU)
  have h₄ : cyclicB p t≤B := by
    rw [cyclicB_factored hp0 ht1]
    apply le_trans _ hB
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (Real.rpow_le_rpow (by positivity) (by linarith only [h₃])
      (one_div_nonneg.mpr hp0.le)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hU0])
        (one_div_le_one_div_of_le hpl0 hpp))
  have hCL' : CL≤(3:ℝ)^(1/p) := hCL.trans (Real.rpow_le_rpow_of_exponent_le
    (by norm_num) (one_div_le_one_div_of_le hp0 hpu))
  have hCU' : (3:ℝ)^(1/p)≤CU := (Real.rpow_le_rpow_of_exponent_le
    (by norm_num) (one_div_le_one_div_of_le hpl0 hpp)).trans hCU
  have hK' := lower_constant_from_root_upper hp hCU1 hCU' hK1
  have hden := cyclic_denominator_pos hp ht0
  have hl := mul_le_mul_of_nonneg_left h₂ (by linarith only [hK0] : 0≤2*K-1)
  have hb := mul_le_mul_of_nonneg_left h₄ (zero_le_one.trans hK0)
  have htail : CL*(2-tu)≤(3:ℝ)^(1/p)*(2-t) := mul_le_mul hCL'
    (by linarith only [htu]) (by linarith only [htmax]) (Real.rpow_nonneg (by norm_num) _)
  have hk := mul_nonneg (sub_nonneg.mpr hK') (show 0≤2*cyclicA p t-cyclicB p t by linarith only [hden])
  obtain ⟨hA',hB'⟩ := cyclic_shift_norms p t ht0
  rw [hA',hB',abs_of_nonneg (by linarith only [ht1])]
  nlinarith only [hfinish,hl,hb,htail,hk]

private theorem rational_pow_le (a b c d m n : ℕ) (hb : 0<b) (hd : 0<d)
    (h : a^m*d^n≤c^n*b^m) :
    ((a:ℝ)/b)^m≤((c:ℝ)/d)^n := by
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  rw [div_pow,div_pow]
  apply (div_le_div_iff₀ (pow_pos hb' _) (pow_pos hd' _)).mpr
  exact_mod_cast h

/- GENERATED CYCLIC SLICE EVIDENCE -/

private theorem cyclic_tile_0 {p t : ℝ}
    (ha : (2547/640:ℝ)≤p) (hb : p≤(4:ℝ)) (hc : (63/128:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(2547/640:ℝ)) (pu:=(4:ℝ)) (tl:=(63/128:ℝ)) (tu:=(1/2:ℝ))
    (A:=(299459/250000:ℝ)) (B:=(10021411/5000000:ℝ)) (CL:=(13160739/10000000:ℝ)) (CU:=(3294801/2500000:ℝ))
    (K:=(13818137/10000000:ℝ)) (L:=(293421/5000000:ℝ)) (U:=(42737/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(10293421/5000000:ℝ)) (X:=(299459/250000:ℝ))
        (by norm_num) 1 4 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 299459 250000 10293421 5000000 4 1 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (293421/5000000:ℝ)+2=(10293421/5000000:ℝ) by norm_num, show 1/(4:ℝ)=(1/4:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(63/128:ℝ)) (X:=(293421/5000000:ℝ))
        (by norm_num) 4 1 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 293421 5000000 63 128 1 4 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5042737/5000000:ℝ)) (X:=(10021411/10000000:ℝ))
        (by norm_num) (by norm_num) 640 2547 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5042737 5000000 10021411 10000000 640 2547 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(42737/10000000:ℝ)=(5042737/5000000:ℝ) by norm_num, show 1/(2547/640:ℝ)=(640/2547:ℝ) by norm_num]
    rw [show (10021411/5000000:ℝ)=2*(10021411/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(65/256:ℝ)) (X:=(42737/10000000:ℝ))
        (by norm_num) (by norm_num) 2547 640 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 65 256 42737 10000000 2547 640 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(63/128:ℝ))/2=(65/256:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13160739/10000000:ℝ))
        (by norm_num) 1 4 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13160739 10000000 3 1 4 1 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(4:ℝ)=(1/4:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(3294801/2500000:ℝ))
        (by norm_num) (by norm_num) 640 2547 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 3294801 2500000 640 2547 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(2547/640:ℝ)=(640/2547:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_1 {p t : ℝ}
    (ha : (2547/640:ℝ)≤p) (hb : p≤(4:ℝ)) (hc : (31/64:ℝ)≤t) (hd : t≤(63/128:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(2547/640:ℝ)) (pu:=(4:ℝ)) (tl:=(31/64:ℝ)) (tu:=(63/128:ℝ))
    (A:=(2394613/2000000:ℝ)) (B:=(10022747/5000000:ℝ)) (CL:=(13160739/10000000:ℝ)) (CU:=(3294801/2500000:ℝ))
    (K:=(13818137/10000000:ℝ)) (L:=(27523/500000:ℝ)) (U:=(22707/5000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(1027523/500000:ℝ)) (X:=(2394613/2000000:ℝ))
        (by norm_num) 1 4 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2394613 2000000 1027523 500000 4 1 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (27523/500000:ℝ)+2=(1027523/500000:ℝ) by norm_num, show 1/(4:ℝ)=(1/4:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(31/64:ℝ)) (X:=(27523/500000:ℝ))
        (by norm_num) 4 1 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 27523 500000 31 64 1 4 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(2522707/2500000:ℝ)) (X:=(10022747/10000000:ℝ))
        (by norm_num) (by norm_num) 640 2547 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2522707 2500000 10022747 10000000 640 2547 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(22707/5000000:ℝ)=(2522707/2500000:ℝ) by norm_num, show 1/(2547/640:ℝ)=(640/2547:ℝ) by norm_num]
    rw [show (10022747/5000000:ℝ)=2*(10022747/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(33/128:ℝ)) (X:=(22707/5000000:ℝ))
        (by norm_num) (by norm_num) 2547 640 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 33 128 22707 5000000 2547 640 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(31/64:ℝ))/2=(33/128:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13160739/10000000:ℝ))
        (by norm_num) 1 4 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13160739 10000000 3 1 4 1 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(4:ℝ)=(1/4:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(3294801/2500000:ℝ))
        (by norm_num) (by norm_num) 640 2547 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 3294801 2500000 640 2547 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(2547/640:ℝ)=(640/2547:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_2 {p t : ℝ}
    (ha : (1267/320:ℝ)≤p) (hb : p≤(2547/640:ℝ)) (hc : (31/64:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(1267/320:ℝ)) (pu:=(2547/640:ℝ)) (tl:=(31/64:ℝ)) (tu:=(1/2:ℝ))
    (A:=(11985271/10000000:ℝ)) (B:=(20047/10000:ℝ)) (CL:=(13179201/10000000:ℝ)) (CU:=(6598941/5000000:ℝ))
    (K:=(6878449/5000000:ℝ)) (L:=(4469/80000:ℝ)) (U:=(23341/5000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(164469/80000:ℝ)) (X:=(11985271/10000000:ℝ))
        (by norm_num) 640 2547 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 11985271 10000000 164469 80000 2547 640 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (4469/80000:ℝ)+2=(164469/80000:ℝ) by norm_num, show 1/(2547/640:ℝ)=(640/2547:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(31/64:ℝ)) (X:=(4469/80000:ℝ))
        (by norm_num) 2547 640 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 4469 80000 31 64 640 2547 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(2523341/2500000:ℝ)) (X:=(20047/20000:ℝ))
        (by norm_num) (by norm_num) 320 1267 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2523341 2500000 20047 20000 320 1267 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(23341/5000000:ℝ)=(2523341/2500000:ℝ) by norm_num, show 1/(1267/320:ℝ)=(320/1267:ℝ) by norm_num]
    rw [show (20047/10000:ℝ)=2*(20047/20000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(33/128:ℝ)) (X:=(23341/5000000:ℝ))
        (by norm_num) (by norm_num) 1267 320 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 33 128 23341 5000000 1267 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(31/64:ℝ))/2=(33/128:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13179201/10000000:ℝ))
        (by norm_num) 640 2547 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13179201 10000000 3 1 2547 640 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(2547/640:ℝ)=(640/2547:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(6598941/5000000:ℝ))
        (by norm_num) (by norm_num) 320 1267 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 6598941 5000000 320 1267 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(1267/320:ℝ)=(320/1267:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_3 {p t : ℝ}
    (ha : (1267/320:ℝ)≤p) (hb : p≤(4:ℝ)) (hc : (15/32:ℝ)≤t) (hd : t≤(31/64:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(1267/320:ℝ)) (pu:=(4:ℝ)) (tl:=(15/32:ℝ)) (tu:=(31/64:ℝ))
    (A:=(11963197/10000000:ℝ)) (B:=(2506609/1250000:ℝ)) (CL:=(13160739/10000000:ℝ)) (CU:=(6598941/5000000:ℝ))
    (K:=(6878449/5000000:ℝ)) (L:=(120699/2500000:ℝ)) (U:=(26269/5000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(5120699/2500000:ℝ)) (X:=(11963197/10000000:ℝ))
        (by norm_num) 1 4 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 11963197 10000000 5120699 2500000 4 1 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (120699/2500000:ℝ)+2=(5120699/2500000:ℝ) by norm_num, show 1/(4:ℝ)=(1/4:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(15/32:ℝ)) (X:=(120699/2500000:ℝ))
        (by norm_num) 4 1 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 120699 2500000 15 32 1 4 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(2526269/2500000:ℝ)) (X:=(2506609/2500000:ℝ))
        (by norm_num) (by norm_num) 320 1267 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2526269 2500000 2506609 2500000 320 1267 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(26269/5000000:ℝ)=(2526269/2500000:ℝ) by norm_num, show 1/(1267/320:ℝ)=(320/1267:ℝ) by norm_num]
    rw [show (2506609/1250000:ℝ)=2*(2506609/2500000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(17/64:ℝ)) (X:=(26269/5000000:ℝ))
        (by norm_num) (by norm_num) 1267 320 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 17 64 26269 5000000 1267 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(15/32:ℝ))/2=(17/64:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13160739/10000000:ℝ))
        (by norm_num) 1 4 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13160739 10000000 3 1 4 1 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(4:ℝ)=(1/4:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(6598941/5000000:ℝ))
        (by norm_num) (by norm_num) 320 1267 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 6598941 5000000 320 1267 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(1267/320:ℝ)=(320/1267:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_4 {p t : ℝ}
    (ha : (2521/640:ℝ)≤p) (hb : p≤(1267/320:ℝ)) (hc : (31/64:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(2521/640:ℝ)) (pu:=(1267/320:ℝ)) (tl:=(31/64:ℝ)) (tu:=(1/2:ℝ))
    (A:=(187463/156250:ℝ)) (B:=(5012139/2500000:ℝ)) (CL:=(13197879/10000000:ℝ)) (CU:=(13216779/10000000:ℝ))
    (K:=(855979/625000:ℝ)) (L:=(566911/10000000:ℝ)) (U:=(9597/2000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20566911/10000000:ℝ)) (X:=(187463/156250:ℝ))
        (by norm_num) 320 1267 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 187463 156250 20566911 10000000 1267 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (566911/10000000:ℝ)+2=(20566911/10000000:ℝ) by norm_num, show 1/(1267/320:ℝ)=(320/1267:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(31/64:ℝ)) (X:=(566911/10000000:ℝ))
        (by norm_num) 1267 320 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 566911 10000000 31 64 320 1267 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(1009597/1000000:ℝ)) (X:=(5012139/5000000:ℝ))
        (by norm_num) (by norm_num) 640 2521 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1009597 1000000 5012139 5000000 640 2521 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(9597/2000000:ℝ)=(1009597/1000000:ℝ) by norm_num, show 1/(2521/640:ℝ)=(640/2521:ℝ) by norm_num]
    rw [show (5012139/2500000:ℝ)=2*(5012139/5000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(33/128:ℝ)) (X:=(9597/2000000:ℝ))
        (by norm_num) (by norm_num) 2521 640 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 33 128 9597 2000000 2521 640 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(31/64:ℝ))/2=(33/128:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13197879/10000000:ℝ))
        (by norm_num) 320 1267 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13197879 10000000 3 1 1267 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(1267/320:ℝ)=(320/1267:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(13216779/10000000:ℝ))
        (by norm_num) (by norm_num) 640 2521 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 13216779 10000000 640 2521 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(2521/640:ℝ)=(640/2521:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_5 {p t : ℝ}
    (ha : (627/160:ℝ)≤p) (hb : p≤(2521/640:ℝ)) (hc : (31/64:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(627/160:ℝ)) (pu:=(2521/640:ℝ)) (tl:=(31/64:ℝ)) (tu:=(1/2:ℝ))
    (A:=(12010151/10000000:ℝ)) (B:=(10025083/5000000:ℝ)) (CL:=(1652097/1250000:ℝ)) (CU:=(132359/100000:ℝ))
    (K:=(13634433/10000000:ℝ)) (L:=(575321/10000000:ℝ)) (U:=(12331/2500000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20575321/10000000:ℝ)) (X:=(12010151/10000000:ℝ))
        (by norm_num) 640 2521 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12010151 10000000 20575321 10000000 2521 640 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (575321/10000000:ℝ)+2=(20575321/10000000:ℝ) by norm_num, show 1/(2521/640:ℝ)=(640/2521:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(31/64:ℝ)) (X:=(575321/10000000:ℝ))
        (by norm_num) 2521 640 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 575321 10000000 31 64 640 2521 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(1262331/1250000:ℝ)) (X:=(10025083/10000000:ℝ))
        (by norm_num) (by norm_num) 160 627 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1262331 1250000 10025083 10000000 160 627 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(12331/2500000:ℝ)=(1262331/1250000:ℝ) by norm_num, show 1/(627/160:ℝ)=(160/627:ℝ) by norm_num]
    rw [show (10025083/5000000:ℝ)=2*(10025083/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(33/128:ℝ)) (X:=(12331/2500000:ℝ))
        (by norm_num) (by norm_num) 627 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 33 128 12331 2500000 627 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(31/64:ℝ))/2=(33/128:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(1652097/1250000:ℝ))
        (by norm_num) 640 2521 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1652097 1250000 3 1 2521 640 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(2521/640:ℝ)=(640/2521:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(132359/100000:ℝ))
        (by norm_num) (by norm_num) 160 627 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 132359 100000 160 627 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(627/160:ℝ)=(160/627:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_6 {p t : ℝ}
    (ha : (627/160:ℝ)≤p) (hb : p≤(1267/320:ℝ)) (hc : (15/32:ℝ)≤t) (hd : t≤(31/64:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(627/160:ℝ)) (pu:=(1267/320:ℝ)) (tl:=(15/32:ℝ)) (tu:=(31/64:ℝ))
    (A:=(239749/200000:ℝ)) (B:=(10028183/5000000:ℝ)) (CL:=(13197879/10000000:ℝ)) (CU:=(132359/100000:ℝ))
    (K:=(13634433/10000000:ℝ)) (L:=(15559/312500:ℝ)) (U:=(11089/2000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(640559/312500:ℝ)) (X:=(239749/200000:ℝ))
        (by norm_num) 320 1267 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 239749 200000 640559 312500 1267 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (15559/312500:ℝ)+2=(640559/312500:ℝ) by norm_num, show 1/(1267/320:ℝ)=(320/1267:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(15/32:ℝ)) (X:=(15559/312500:ℝ))
        (by norm_num) 1267 320 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 15559 312500 15 32 320 1267 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(1011089/1000000:ℝ)) (X:=(10028183/10000000:ℝ))
        (by norm_num) (by norm_num) 160 627 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1011089 1000000 10028183 10000000 160 627 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(11089/2000000:ℝ)=(1011089/1000000:ℝ) by norm_num, show 1/(627/160:ℝ)=(160/627:ℝ) by norm_num]
    rw [show (10028183/5000000:ℝ)=2*(10028183/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(17/64:ℝ)) (X:=(11089/2000000:ℝ))
        (by norm_num) (by norm_num) 627 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 17 64 11089 2000000 627 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(15/32:ℝ))/2=(17/64:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13197879/10000000:ℝ))
        (by norm_num) 320 1267 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13197879 10000000 3 1 1267 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(1267/320:ℝ)=(320/1267:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(132359/100000:ℝ))
        (by norm_num) (by norm_num) 160 627 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 132359 100000 160 627 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(627/160:ℝ)=(160/627:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_7 {p t : ℝ}
    (ha : (1267/320:ℝ)≤p) (hb : p≤(4:ℝ)) (hc : (7/16:ℝ)≤t) (hd : t≤(15/32:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(1267/320:ℝ)) (pu:=(4:ℝ)) (tl:=(7/16:ℝ)) (tu:=(15/32:ℝ))
    (A:=(149327/125000:ℝ)) (B:=(10033117/5000000:ℝ)) (CL:=(13160739/10000000:ℝ)) (CU:=(6598941/5000000:ℝ))
    (K:=(6878449/5000000:ℝ)) (L:=(183181/5000000:ℝ)) (U:=(65881/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(10183181/5000000:ℝ)) (X:=(149327/125000:ℝ))
        (by norm_num) 1 4 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 149327 125000 10183181 5000000 4 1 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (183181/5000000:ℝ)+2=(10183181/5000000:ℝ) by norm_num, show 1/(4:ℝ)=(1/4:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(7/16:ℝ)) (X:=(183181/5000000:ℝ))
        (by norm_num) 4 1 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 183181 5000000 7 16 1 4 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5065881/5000000:ℝ)) (X:=(10033117/10000000:ℝ))
        (by norm_num) (by norm_num) 320 1267 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5065881 5000000 10033117 10000000 320 1267 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(65881/10000000:ℝ)=(5065881/5000000:ℝ) by norm_num, show 1/(1267/320:ℝ)=(320/1267:ℝ) by norm_num]
    rw [show (10033117/5000000:ℝ)=2*(10033117/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(9/32:ℝ)) (X:=(65881/10000000:ℝ))
        (by norm_num) (by norm_num) 1267 320 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 9 32 65881 10000000 1267 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(7/16:ℝ))/2=(9/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13160739/10000000:ℝ))
        (by norm_num) 1 4 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13160739 10000000 3 1 4 1 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(4:ℝ)=(1/4:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(6598941/5000000:ℝ))
        (by norm_num) (by norm_num) 320 1267 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 6598941 5000000 320 1267 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(1267/320:ℝ)=(320/1267:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_8 {p t : ℝ}
    (ha : (627/160:ℝ)≤p) (hb : p≤(1267/320:ℝ)) (hc : (7/16:ℝ)≤t) (hd : t≤(15/32:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(627/160:ℝ)) (pu:=(1267/320:ℝ)) (tl:=(7/16:ℝ)) (tu:=(15/32:ℝ))
    (A:=(11969833/10000000:ℝ)) (B:=(5017611/2500000:ℝ)) (CL:=(13197879/10000000:ℝ)) (CU:=(132359/100000:ℝ))
    (K:=(13634433/10000000:ℝ)) (L:=(3031/80000:ℝ)) (U:=(13873/2000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(163031/80000:ℝ)) (X:=(11969833/10000000:ℝ))
        (by norm_num) 320 1267 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 11969833 10000000 163031 80000 1267 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (3031/80000:ℝ)+2=(163031/80000:ℝ) by norm_num, show 1/(1267/320:ℝ)=(320/1267:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(7/16:ℝ)) (X:=(3031/80000:ℝ))
        (by norm_num) 1267 320 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3031 80000 7 16 320 1267 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(1013873/1000000:ℝ)) (X:=(5017611/5000000:ℝ))
        (by norm_num) (by norm_num) 160 627 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1013873 1000000 5017611 5000000 160 627 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(13873/2000000:ℝ)=(1013873/1000000:ℝ) by norm_num, show 1/(627/160:ℝ)=(160/627:ℝ) by norm_num]
    rw [show (5017611/2500000:ℝ)=2*(5017611/5000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(9/32:ℝ)) (X:=(13873/2000000:ℝ))
        (by norm_num) (by norm_num) 627 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 9 32 13873 2000000 627 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(7/16:ℝ))/2=(9/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13197879/10000000:ℝ))
        (by norm_num) 320 1267 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13197879 10000000 3 1 1267 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(1267/320:ℝ)=(320/1267:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(132359/100000:ℝ))
        (by norm_num) (by norm_num) 160 627 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 132359 100000 160 627 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(627/160:ℝ)=(160/627:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_9 {p t : ℝ}
    (ha : (499/128:ℝ)≤p) (hb : p≤(627/160:ℝ)) (hc : (31/64:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(499/128:ℝ)) (pu:=(627/160:ℝ)) (tl:=(31/64:ℝ)) (tu:=(1/2:ℝ))
    (A:=(751427/625000:ℝ)) (B:=(2005183/1000000:ℝ)) (CL:=(13235897/10000000:ℝ)) (CU:=(828453/625000:ℝ))
    (K:=(13573207/10000000:ℝ)) (L:=(116771/2000000:ℝ)) (U:=(50701/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(4116771/2000000:ℝ)) (X:=(751427/625000:ℝ))
        (by norm_num) 160 627 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 751427 625000 4116771 2000000 627 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (116771/2000000:ℝ)+2=(4116771/2000000:ℝ) by norm_num, show 1/(627/160:ℝ)=(160/627:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(31/64:ℝ)) (X:=(116771/2000000:ℝ))
        (by norm_num) 627 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 116771 2000000 31 64 160 627 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5050701/5000000:ℝ)) (X:=(2005183/2000000:ℝ))
        (by norm_num) (by norm_num) 128 499 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5050701 5000000 2005183 2000000 128 499 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(50701/10000000:ℝ)=(5050701/5000000:ℝ) by norm_num, show 1/(499/128:ℝ)=(128/499:ℝ) by norm_num]
    rw [show (2005183/1000000:ℝ)=2*(2005183/2000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(33/128:ℝ)) (X:=(50701/10000000:ℝ))
        (by norm_num) (by norm_num) 499 128 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 33 128 50701 10000000 499 128 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(31/64:ℝ))/2=(33/128:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13235897/10000000:ℝ))
        (by norm_num) 160 627 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13235897 10000000 3 1 627 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(627/160:ℝ)=(160/627:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(828453/625000:ℝ))
        (by norm_num) (by norm_num) 128 499 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 828453 625000 128 499 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(499/128:ℝ)=(128/499:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_10 {p t : ℝ}
    (ha : (1241/320:ℝ)≤p) (hb : p≤(499/128:ℝ)) (hc : (31/64:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(1241/320:ℝ)) (pu:=(499/128:ℝ)) (tl:=(31/64:ℝ)) (tu:=(1/2:ℝ))
    (A:=(3008919/2500000:ℝ)) (B:=(1253347/625000:ℝ)) (CL:=(2651049/2000000:ℝ)) (CU:=(3318707/2500000:ℝ))
    (K:=(13511983/10000000:ℝ)) (L:=(118503/2000000:ℝ)) (U:=(52117/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(4118503/2000000:ℝ)) (X:=(3008919/2500000:ℝ))
        (by norm_num) 128 499 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3008919 2500000 4118503 2000000 499 128 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (118503/2000000:ℝ)+2=(4118503/2000000:ℝ) by norm_num, show 1/(499/128:ℝ)=(128/499:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(31/64:ℝ)) (X:=(118503/2000000:ℝ))
        (by norm_num) 499 128 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 118503 2000000 31 64 128 499 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5052117/5000000:ℝ)) (X:=(1253347/1250000:ℝ))
        (by norm_num) (by norm_num) 320 1241 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5052117 5000000 1253347 1250000 320 1241 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(52117/10000000:ℝ)=(5052117/5000000:ℝ) by norm_num, show 1/(1241/320:ℝ)=(320/1241:ℝ) by norm_num]
    rw [show (1253347/625000:ℝ)=2*(1253347/1250000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(33/128:ℝ)) (X:=(52117/10000000:ℝ))
        (by norm_num) (by norm_num) 1241 320 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 33 128 52117 10000000 1241 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(31/64:ℝ))/2=(33/128:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(2651049/2000000:ℝ))
        (by norm_num) 128 499 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2651049 2000000 3 1 499 128 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(499/128:ℝ)=(128/499:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(3318707/2500000:ℝ))
        (by norm_num) (by norm_num) 320 1241 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 3318707 2500000 320 1241 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(1241/320:ℝ)=(320/1241:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_11 {p t : ℝ}
    (ha : (1241/320:ℝ)≤p) (hb : p≤(627/160:ℝ)) (hc : (15/32:ℝ)≤t) (hd : t≤(31/64:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(1241/320:ℝ)) (pu:=(627/160:ℝ)) (tl:=(15/32:ℝ)) (tu:=(31/64:ℝ))
    (A:=(480493/400000:ℝ)) (B:=(10030047/5000000:ℝ)) (CL:=(13235897/10000000:ℝ)) (CU:=(3318707/2500000:ℝ))
    (K:=(13511983/10000000:ℝ)) (L:=(128363/2500000:ℝ)) (U:=(58513/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(5128363/2500000:ℝ)) (X:=(480493/400000:ℝ))
        (by norm_num) 160 627 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 480493 400000 5128363 2500000 627 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (128363/2500000:ℝ)+2=(5128363/2500000:ℝ) by norm_num, show 1/(627/160:ℝ)=(160/627:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(15/32:ℝ)) (X:=(128363/2500000:ℝ))
        (by norm_num) 627 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 128363 2500000 15 32 160 627 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5058513/5000000:ℝ)) (X:=(10030047/10000000:ℝ))
        (by norm_num) (by norm_num) 320 1241 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5058513 5000000 10030047 10000000 320 1241 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(58513/10000000:ℝ)=(5058513/5000000:ℝ) by norm_num, show 1/(1241/320:ℝ)=(320/1241:ℝ) by norm_num]
    rw [show (10030047/5000000:ℝ)=2*(10030047/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(17/64:ℝ)) (X:=(58513/10000000:ℝ))
        (by norm_num) (by norm_num) 1241 320 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 17 64 58513 10000000 1241 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(15/32:ℝ))/2=(17/64:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13235897/10000000:ℝ))
        (by norm_num) 160 627 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13235897 10000000 3 1 627 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(627/160:ℝ)=(160/627:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(3318707/2500000:ℝ))
        (by norm_num) (by norm_num) 320 1241 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 3318707 2500000 320 1241 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(1241/320:ℝ)=(320/1241:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_12 {p t : ℝ}
    (ha : (2469/640:ℝ)≤p) (hb : p≤(1241/320:ℝ)) (hc : (31/64:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(2469/640:ℝ)) (pu:=(1241/320:ℝ)) (tl:=(31/64:ℝ)) (tu:=(1/2:ℝ))
    (A:=(753043/625000:ℝ)) (B:=(2005533/1000000:ℝ)) (CL:=(530993/400000:ℝ)) (CU:=(13294643/10000000:ℝ))
    (K:=(6725383/5000000:ℝ)) (L:=(75163/1250000:ℝ)) (U:=(53571/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(2575163/1250000:ℝ)) (X:=(753043/625000:ℝ))
        (by norm_num) 320 1241 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 753043 625000 2575163 1250000 1241 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (75163/1250000:ℝ)+2=(2575163/1250000:ℝ) by norm_num, show 1/(1241/320:ℝ)=(320/1241:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(31/64:ℝ)) (X:=(75163/1250000:ℝ))
        (by norm_num) 1241 320 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 75163 1250000 31 64 320 1241 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5053571/5000000:ℝ)) (X:=(2005533/2000000:ℝ))
        (by norm_num) (by norm_num) 640 2469 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5053571 5000000 2005533 2000000 640 2469 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(53571/10000000:ℝ)=(5053571/5000000:ℝ) by norm_num, show 1/(2469/640:ℝ)=(640/2469:ℝ) by norm_num]
    rw [show (2005533/1000000:ℝ)=2*(2005533/2000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(33/128:ℝ)) (X:=(53571/10000000:ℝ))
        (by norm_num) (by norm_num) 2469 640 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 33 128 53571 10000000 2469 640 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(31/64:ℝ))/2=(33/128:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(530993/400000:ℝ))
        (by norm_num) 320 1241 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 530993 400000 3 1 1241 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(1241/320:ℝ)=(320/1241:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(13294643/10000000:ℝ))
        (by norm_num) (by norm_num) 640 2469 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 13294643 10000000 640 2469 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(2469/640:ℝ)=(640/2469:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_13 {p t : ℝ}
    (ha : (307/80:ℝ)≤p) (hb : p≤(2469/640:ℝ)) (hc : (31/64:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(307/80:ℝ)) (pu:=(2469/640:ℝ)) (tl:=(31/64:ℝ)) (tu:=(1/2:ℝ))
    (A:=(12061871/10000000:ℝ)) (B:=(2005717/1000000:ℝ)) (CL:=(166183/125000:ℝ)) (CU:=(6657349/5000000:ℝ))
    (K:=(836847/625000:ℝ)) (L:=(38139/625000:ℝ)) (U:=(55067/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(1288139/625000:ℝ)) (X:=(12061871/10000000:ℝ))
        (by norm_num) 640 2469 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12061871 10000000 1288139 625000 2469 640 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (38139/625000:ℝ)+2=(1288139/625000:ℝ) by norm_num, show 1/(2469/640:ℝ)=(640/2469:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(31/64:ℝ)) (X:=(38139/625000:ℝ))
        (by norm_num) 2469 640 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 38139 625000 31 64 640 2469 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5055067/5000000:ℝ)) (X:=(2005717/2000000:ℝ))
        (by norm_num) (by norm_num) 80 307 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5055067 5000000 2005717 2000000 80 307 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(55067/10000000:ℝ)=(5055067/5000000:ℝ) by norm_num, show 1/(307/80:ℝ)=(80/307:ℝ) by norm_num]
    rw [show (2005717/1000000:ℝ)=2*(2005717/2000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(33/128:ℝ)) (X:=(55067/10000000:ℝ))
        (by norm_num) (by norm_num) 307 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 33 128 55067 10000000 307 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(31/64:ℝ))/2=(33/128:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(166183/125000:ℝ))
        (by norm_num) 640 2469 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 166183 125000 3 1 2469 640 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(2469/640:ℝ)=(640/2469:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(6657349/5000000:ℝ))
        (by norm_num) (by norm_num) 80 307 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 6657349 5000000 80 307 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(307/80:ℝ)=(80/307:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_14 {p t : ℝ}
    (ha : (307/80:ℝ)≤p) (hb : p≤(1241/320:ℝ)) (hc : (15/32:ℝ)≤t) (hd : t≤(31/64:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(307/80:ℝ)) (pu:=(1241/320:ℝ)) (tl:=(15/32:ℝ)) (tu:=(31/64:ℝ))
    (A:=(6018923/5000000:ℝ)) (B:=(10032039/5000000:ℝ)) (CL:=(530993/400000:ℝ)) (CU:=(6657349/5000000:ℝ))
    (K:=(836847/625000:ℝ)) (L:=(264751/5000000:ℝ)) (U:=(61751/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(10264751/5000000:ℝ)) (X:=(6018923/5000000:ℝ))
        (by norm_num) 320 1241 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6018923 5000000 10264751 5000000 1241 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (264751/5000000:ℝ)+2=(10264751/5000000:ℝ) by norm_num, show 1/(1241/320:ℝ)=(320/1241:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(15/32:ℝ)) (X:=(264751/5000000:ℝ))
        (by norm_num) 1241 320 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 264751 5000000 15 32 320 1241 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5061751/5000000:ℝ)) (X:=(10032039/10000000:ℝ))
        (by norm_num) (by norm_num) 80 307 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5061751 5000000 10032039 10000000 80 307 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(61751/10000000:ℝ)=(5061751/5000000:ℝ) by norm_num, show 1/(307/80:ℝ)=(80/307:ℝ) by norm_num]
    rw [show (10032039/5000000:ℝ)=2*(10032039/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(17/64:ℝ)) (X:=(61751/10000000:ℝ))
        (by norm_num) (by norm_num) 307 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 17 64 61751 10000000 307 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(15/32:ℝ))/2=(17/64:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(530993/400000:ℝ))
        (by norm_num) 320 1241 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 530993 400000 3 1 1241 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(1241/320:ℝ)=(320/1241:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(6657349/5000000:ℝ))
        (by norm_num) (by norm_num) 80 307 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 6657349 5000000 80 307 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(307/80:ℝ)=(80/307:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_15 {p t : ℝ}
    (ha : (1241/320:ℝ)≤p) (hb : p≤(627/160:ℝ)) (hc : (7/16:ℝ)≤t) (hd : t≤(15/32:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(1241/320:ℝ)) (pu:=(627/160:ℝ)) (tl:=(7/16:ℝ)) (tu:=(15/32:ℝ))
    (A:=(2998527/2500000:ℝ)) (B:=(10037463/5000000:ℝ)) (CL:=(13235897/10000000:ℝ)) (CU:=(3318707/2500000:ℝ))
    (K:=(13511983/10000000:ℝ)) (L:=(78363/2000000:ℝ)) (U:=(73033/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(4078363/2000000:ℝ)) (X:=(2998527/2500000:ℝ))
        (by norm_num) 160 627 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2998527 2500000 4078363 2000000 627 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (78363/2000000:ℝ)+2=(4078363/2000000:ℝ) by norm_num, show 1/(627/160:ℝ)=(160/627:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(7/16:ℝ)) (X:=(78363/2000000:ℝ))
        (by norm_num) 627 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 78363 2000000 7 16 160 627 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5073033/5000000:ℝ)) (X:=(10037463/10000000:ℝ))
        (by norm_num) (by norm_num) 320 1241 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5073033 5000000 10037463 10000000 320 1241 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(73033/10000000:ℝ)=(5073033/5000000:ℝ) by norm_num, show 1/(1241/320:ℝ)=(320/1241:ℝ) by norm_num]
    rw [show (10037463/5000000:ℝ)=2*(10037463/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(9/32:ℝ)) (X:=(73033/10000000:ℝ))
        (by norm_num) (by norm_num) 1241 320 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 9 32 73033 10000000 1241 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(7/16:ℝ))/2=(9/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13235897/10000000:ℝ))
        (by norm_num) 160 627 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13235897 10000000 3 1 627 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(627/160:ℝ)=(160/627:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(3318707/2500000:ℝ))
        (by norm_num) (by norm_num) 320 1241 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 3318707 2500000 320 1241 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(1241/320:ℝ)=(320/1241:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_16 {p t : ℝ}
    (ha : (307/80:ℝ)≤p) (hb : p≤(1241/320:ℝ)) (hc : (7/16:ℝ)≤t) (hd : t≤(15/32:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(307/80:ℝ)) (pu:=(1241/320:ℝ)) (tl:=(7/16:ℝ)) (tu:=(15/32:ℝ))
    (A:=(12019009/10000000:ℝ)) (B:=(2509963/1250000:ℝ)) (CL:=(530993/400000:ℝ)) (CU:=(6657349/5000000:ℝ))
    (K:=(836847/625000:ℝ)) (L:=(405197/10000000:ℝ)) (U:=(2403/312500:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20405197/10000000:ℝ)) (X:=(12019009/10000000:ℝ))
        (by norm_num) 320 1241 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12019009 10000000 20405197 10000000 1241 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (405197/10000000:ℝ)+2=(20405197/10000000:ℝ) by norm_num, show 1/(1241/320:ℝ)=(320/1241:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(7/16:ℝ)) (X:=(405197/10000000:ℝ))
        (by norm_num) 1241 320 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 405197 10000000 7 16 320 1241 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(158653/156250:ℝ)) (X:=(2509963/2500000:ℝ))
        (by norm_num) (by norm_num) 80 307 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 158653 156250 2509963 2500000 80 307 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(2403/312500:ℝ)=(158653/156250:ℝ) by norm_num, show 1/(307/80:ℝ)=(80/307:ℝ) by norm_num]
    rw [show (2509963/1250000:ℝ)=2*(2509963/2500000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(9/32:ℝ)) (X:=(2403/312500:ℝ))
        (by norm_num) (by norm_num) 307 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 9 32 2403 312500 307 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(7/16:ℝ))/2=(9/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(530993/400000:ℝ))
        (by norm_num) 320 1241 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 530993 400000 3 1 1241 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(1241/320:ℝ)=(320/1241:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(6657349/5000000:ℝ))
        (by norm_num) (by norm_num) 80 307 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 6657349 5000000 80 307 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(307/80:ℝ)=(80/307:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_17 {p t : ℝ}
    (ha : (627/160:ℝ)≤p) (hb : p≤(4:ℝ)) (hc : (3/8:ℝ)≤t) (hd : t≤(7/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(627/160:ℝ)) (pu:=(4:ℝ)) (tl:=(3/8:ℝ)) (tu:=(7/16:ℝ))
    (A:=(11921357/10000000:ℝ)) (B:=(5026543/2500000:ℝ)) (CL:=(13160739/10000000:ℝ)) (CU:=(132359/100000:ℝ))
    (K:=(13634433/10000000:ℝ)) (L:=(24719/1250000:ℝ)) (U:=(104821/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(2524719/1250000:ℝ)) (X:=(11921357/10000000:ℝ))
        (by norm_num) 1 4 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 11921357 10000000 2524719 1250000 4 1 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (24719/1250000:ℝ)+2=(2524719/1250000:ℝ) by norm_num, show 1/(4:ℝ)=(1/4:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3/8:ℝ)) (X:=(24719/1250000:ℝ))
        (by norm_num) 4 1 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 24719 1250000 3 8 1 4 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5104821/5000000:ℝ)) (X:=(5026543/5000000:ℝ))
        (by norm_num) (by norm_num) 160 627 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5104821 5000000 5026543 5000000 160 627 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(104821/10000000:ℝ)=(5104821/5000000:ℝ) by norm_num, show 1/(627/160:ℝ)=(160/627:ℝ) by norm_num]
    rw [show (5026543/2500000:ℝ)=2*(5026543/5000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(5/16:ℝ)) (X:=(104821/10000000:ℝ))
        (by norm_num) (by norm_num) 627 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5 16 104821 10000000 627 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(3/8:ℝ))/2=(5/16:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13160739/10000000:ℝ))
        (by norm_num) 1 4 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13160739 10000000 3 1 4 1 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(4:ℝ)=(1/4:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(132359/100000:ℝ))
        (by norm_num) (by norm_num) 160 627 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 132359 100000 160 627 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(627/160:ℝ)=(160/627:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_18 {p t : ℝ}
    (ha : (307/80:ℝ)≤p) (hb : p≤(627/160:ℝ)) (hc : (3/8:ℝ)≤t) (hd : t≤(7/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(307/80:ℝ)) (pu:=(627/160:ℝ)) (tl:=(3/8:ℝ)) (tu:=(7/16:ℝ))
    (A:=(2991839/2500000:ℝ)) (B:=(5029771/2500000:ℝ)) (CL:=(13235897/10000000:ℝ)) (CU:=(6657349/5000000:ℝ))
    (K:=(836847/625000:ℝ)) (L:=(214157/10000000:ℝ)) (U:=(115211/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20214157/10000000:ℝ)) (X:=(2991839/2500000:ℝ))
        (by norm_num) 160 627 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2991839 2500000 20214157 10000000 627 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (214157/10000000:ℝ)+2=(20214157/10000000:ℝ) by norm_num, show 1/(627/160:ℝ)=(160/627:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3/8:ℝ)) (X:=(214157/10000000:ℝ))
        (by norm_num) 627 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 214157 10000000 3 8 160 627 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5115211/5000000:ℝ)) (X:=(5029771/5000000:ℝ))
        (by norm_num) (by norm_num) 80 307 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5115211 5000000 5029771 5000000 80 307 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(115211/10000000:ℝ)=(5115211/5000000:ℝ) by norm_num, show 1/(307/80:ℝ)=(80/307:ℝ) by norm_num]
    rw [show (5029771/2500000:ℝ)=2*(5029771/5000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(5/16:ℝ)) (X:=(115211/10000000:ℝ))
        (by norm_num) (by norm_num) 307 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5 16 115211 10000000 307 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(3/8:ℝ))/2=(5/16:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13235897/10000000:ℝ))
        (by norm_num) 160 627 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13235897 10000000 3 1 627 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(627/160:ℝ)=(160/627:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(6657349/5000000:ℝ))
        (by norm_num) (by norm_num) 80 307 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 6657349 5000000 80 307 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(307/80:ℝ)=(80/307:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_19 {p t : ℝ}
    (ha : (243/64:ℝ)≤p) (hb : p≤(307/80:ℝ)) (hc : (31/64:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(243/64:ℝ)) (pu:=(307/80:ℝ)) (tl:=(31/64:ℝ)) (tu:=(1/2:ℝ))
    (A:=(12075227/10000000:ℝ)) (B:=(10030519/5000000:ℝ)) (CL:=(2662939/2000000:ℝ)) (CU:=(2671109/2000000:ℝ))
    (K:=(6633569/5000000:ℝ)) (L:=(24771/400000:ℝ)) (U:=(7273/1250000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(824771/400000:ℝ)) (X:=(12075227/10000000:ℝ))
        (by norm_num) 80 307 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12075227 10000000 824771 400000 307 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (24771/400000:ℝ)+2=(824771/400000:ℝ) by norm_num, show 1/(307/80:ℝ)=(80/307:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(31/64:ℝ)) (X:=(24771/400000:ℝ))
        (by norm_num) 307 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 24771 400000 31 64 80 307 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(632273/625000:ℝ)) (X:=(10030519/10000000:ℝ))
        (by norm_num) (by norm_num) 64 243 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 632273 625000 10030519 10000000 64 243 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(7273/1250000:ℝ)=(632273/625000:ℝ) by norm_num, show 1/(243/64:ℝ)=(64/243:ℝ) by norm_num]
    rw [show (10030519/5000000:ℝ)=2*(10030519/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(33/128:ℝ)) (X:=(7273/1250000:ℝ))
        (by norm_num) (by norm_num) 243 64 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 33 128 7273 1250000 243 64 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(31/64:ℝ))/2=(33/128:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(2662939/2000000:ℝ))
        (by norm_num) 80 307 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2662939 2000000 3 1 307 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(307/80:ℝ)=(80/307:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(2671109/2000000:ℝ))
        (by norm_num) (by norm_num) 64 243 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 2671109 2000000 64 243 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(243/64:ℝ)=(64/243:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_20 {p t : ℝ}
    (ha : (243/64:ℝ)≤p) (hb : p≤(307/80:ℝ)) (hc : (15/32:ℝ)≤t) (hd : t≤(31/64:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(243/64:ℝ)) (pu:=(307/80:ℝ)) (tl:=(15/32:ℝ)) (tu:=(31/64:ℝ))
    (A:=(6032019/5000000:ℝ)) (B:=(2006833/1000000:ℝ)) (CL:=(2662939/2000000:ℝ)) (CU:=(2671109/2000000:ℝ))
    (K:=(6633569/5000000:ℝ)) (L:=(273027/5000000:ℝ)) (U:=(4073/625000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(10273027/5000000:ℝ)) (X:=(6032019/5000000:ℝ))
        (by norm_num) 80 307 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6032019 5000000 10273027 5000000 307 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (273027/5000000:ℝ)+2=(10273027/5000000:ℝ) by norm_num, show 1/(307/80:ℝ)=(80/307:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(15/32:ℝ)) (X:=(273027/5000000:ℝ))
        (by norm_num) 307 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 273027 5000000 15 32 80 307 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(316573/312500:ℝ)) (X:=(2006833/2000000:ℝ))
        (by norm_num) (by norm_num) 64 243 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 316573 312500 2006833 2000000 64 243 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(4073/625000:ℝ)=(316573/312500:ℝ) by norm_num, show 1/(243/64:ℝ)=(64/243:ℝ) by norm_num]
    rw [show (2006833/1000000:ℝ)=2*(2006833/2000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(17/64:ℝ)) (X:=(4073/625000:ℝ))
        (by norm_num) (by norm_num) 243 64 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 17 64 4073 625000 243 64 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(15/32:ℝ))/2=(17/64:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(2662939/2000000:ℝ))
        (by norm_num) 80 307 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2662939 2000000 3 1 307 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(307/80:ℝ)=(80/307:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(2671109/2000000:ℝ))
        (by norm_num) (by norm_num) 64 243 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 2671109 2000000 64 243 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(243/64:ℝ)=(64/243:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_21 {p t : ℝ}
    (ha : (601/160:ℝ)≤p) (hb : p≤(243/64:ℝ)) (hc : (31/64:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(601/160:ℝ)) (pu:=(243/64:ℝ)) (tl:=(31/64:ℝ)) (tu:=(1/2:ℝ))
    (A:=(6051237/5000000:ℝ)) (B:=(10032589/5000000:ℝ)) (CL:=(6677771/5000000:ℝ)) (CU:=(2679481/2000000:ℝ))
    (K:=(6572371/5000000:ℝ)) (L:=(79723/1250000:ℝ)) (U:=(30739/5000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(2579723/1250000:ℝ)) (X:=(6051237/5000000:ℝ))
        (by norm_num) 64 243 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6051237 5000000 2579723 1250000 243 64 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (79723/1250000:ℝ)+2=(2579723/1250000:ℝ) by norm_num, show 1/(243/64:ℝ)=(64/243:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(31/64:ℝ)) (X:=(79723/1250000:ℝ))
        (by norm_num) 243 64 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 79723 1250000 31 64 64 243 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(2530739/2500000:ℝ)) (X:=(10032589/10000000:ℝ))
        (by norm_num) (by norm_num) 160 601 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2530739 2500000 10032589 10000000 160 601 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(30739/5000000:ℝ)=(2530739/2500000:ℝ) by norm_num, show 1/(601/160:ℝ)=(160/601:ℝ) by norm_num]
    rw [show (10032589/5000000:ℝ)=2*(10032589/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(33/128:ℝ)) (X:=(30739/5000000:ℝ))
        (by norm_num) (by norm_num) 601 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 33 128 30739 5000000 601 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(31/64:ℝ))/2=(33/128:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(6677771/5000000:ℝ))
        (by norm_num) 64 243 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6677771 5000000 3 1 243 64 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(243/64:ℝ)=(64/243:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(2679481/2000000:ℝ))
        (by norm_num) (by norm_num) 160 601 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 2679481 2000000 160 601 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(601/160:ℝ)=(160/601:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_22 {p t : ℝ}
    (ha : (601/160:ℝ)≤p) (hb : p≤(243/64:ℝ)) (hc : (15/32:ℝ)≤t) (hd : t≤(31/64:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(601/160:ℝ)) (pu:=(243/64:ℝ)) (tl:=(15/32:ℝ)) (tu:=(31/64:ℝ))
    (A:=(755683/625000:ℝ)) (B:=(2509109/1250000:ℝ)) (CL:=(6677771/5000000:ℝ)) (CU:=(2679481/2000000:ℝ))
    (K:=(6572371/5000000:ℝ)) (L:=(140781/2500000:ℝ)) (U:=(68773/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(5140781/2500000:ℝ)) (X:=(755683/625000:ℝ))
        (by norm_num) 64 243 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 755683 625000 5140781 2500000 243 64 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (140781/2500000:ℝ)+2=(5140781/2500000:ℝ) by norm_num, show 1/(243/64:ℝ)=(64/243:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(15/32:ℝ)) (X:=(140781/2500000:ℝ))
        (by norm_num) 243 64 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 140781 2500000 15 32 64 243 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5068773/5000000:ℝ)) (X:=(2509109/2500000:ℝ))
        (by norm_num) (by norm_num) 160 601 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5068773 5000000 2509109 2500000 160 601 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(68773/10000000:ℝ)=(5068773/5000000:ℝ) by norm_num, show 1/(601/160:ℝ)=(160/601:ℝ) by norm_num]
    rw [show (2509109/1250000:ℝ)=2*(2509109/2500000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(17/64:ℝ)) (X:=(68773/10000000:ℝ))
        (by norm_num) (by norm_num) 601 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 17 64 68773 10000000 601 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(15/32:ℝ))/2=(17/64:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(6677771/5000000:ℝ))
        (by norm_num) 64 243 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6677771 5000000 3 1 243 64 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(243/64:ℝ)=(64/243:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(2679481/2000000:ℝ))
        (by norm_num) (by norm_num) 160 601 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 2679481 2000000 160 601 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(601/160:ℝ)=(160/601:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_23 {p t : ℝ}
    (ha : (601/160:ℝ)≤p) (hb : p≤(307/80:ℝ)) (hc : (7/16:ℝ)≤t) (hd : t≤(15/32:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(601/160:ℝ)) (pu:=(307/80:ℝ)) (tl:=(7/16:ℝ)) (tu:=(15/32:ℝ))
    (A:=(12044559/10000000:ℝ)) (B:=(2511277/1250000:ℝ)) (CL:=(2662939/2000000:ℝ)) (CU:=(2679481/2000000:ℝ))
    (K:=(6572371/5000000:ℝ)) (L:=(104759/2500000:ℝ)) (U:=(21311/2500000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(5104759/2500000:ℝ)) (X:=(12044559/10000000:ℝ))
        (by norm_num) 80 307 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12044559 10000000 5104759 2500000 307 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (104759/2500000:ℝ)+2=(5104759/2500000:ℝ) by norm_num, show 1/(307/80:ℝ)=(80/307:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(7/16:ℝ)) (X:=(104759/2500000:ℝ))
        (by norm_num) 307 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 104759 2500000 7 16 80 307 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(1271311/1250000:ℝ)) (X:=(2511277/2500000:ℝ))
        (by norm_num) (by norm_num) 160 601 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1271311 1250000 2511277 2500000 160 601 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(21311/2500000:ℝ)=(1271311/1250000:ℝ) by norm_num, show 1/(601/160:ℝ)=(160/601:ℝ) by norm_num]
    rw [show (2511277/1250000:ℝ)=2*(2511277/2500000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(9/32:ℝ)) (X:=(21311/2500000:ℝ))
        (by norm_num) (by norm_num) 601 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 9 32 21311 2500000 601 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(7/16:ℝ))/2=(9/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(2662939/2000000:ℝ))
        (by norm_num) 80 307 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2662939 2000000 3 1 307 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(307/80:ℝ)=(80/307:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(2679481/2000000:ℝ))
        (by norm_num) (by norm_num) 160 601 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 2679481 2000000 160 601 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(601/160:ℝ)=(160/601:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_24 {p t : ℝ}
    (ha : (1189/320:ℝ)≤p) (hb : p≤(601/160:ℝ)) (hc : (31/64:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(1189/320:ℝ)) (pu:=(601/160:ℝ)) (tl:=(31/64:ℝ)) (tu:=(1/2:ℝ))
    (A:=(6065229/5000000:ℝ)) (B:=(5017401/2500000:ℝ)) (CL:=(6698701/5000000:ℝ)) (CU:=(3360079/2500000:ℝ))
    (K:=(3255591/2500000:ℝ)) (L:=(131369/2000000:ℝ)) (U:=(64959/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(4131369/2000000:ℝ)) (X:=(6065229/5000000:ℝ))
        (by norm_num) 160 601 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6065229 5000000 4131369 2000000 601 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (131369/2000000:ℝ)+2=(4131369/2000000:ℝ) by norm_num, show 1/(601/160:ℝ)=(160/601:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(31/64:ℝ)) (X:=(131369/2000000:ℝ))
        (by norm_num) 601 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 131369 2000000 31 64 160 601 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5064959/5000000:ℝ)) (X:=(5017401/5000000:ℝ))
        (by norm_num) (by norm_num) 320 1189 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5064959 5000000 5017401 5000000 320 1189 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(64959/10000000:ℝ)=(5064959/5000000:ℝ) by norm_num, show 1/(1189/320:ℝ)=(320/1189:ℝ) by norm_num]
    rw [show (5017401/2500000:ℝ)=2*(5017401/5000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(33/128:ℝ)) (X:=(64959/10000000:ℝ))
        (by norm_num) (by norm_num) 1189 320 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 33 128 64959 10000000 1189 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(31/64:ℝ))/2=(33/128:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(6698701/5000000:ℝ))
        (by norm_num) 160 601 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6698701 5000000 3 1 601 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(601/160:ℝ)=(160/601:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(3360079/2500000:ℝ))
        (by norm_num) (by norm_num) 320 1189 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 3360079 2500000 320 1189 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(1189/320:ℝ)=(320/1189:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_25 {p t : ℝ}
    (ha : (1189/320:ℝ)≤p) (hb : p≤(601/160:ℝ)) (hc : (15/32:ℝ)≤t) (hd : t≤(31/64:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(1189/320:ℝ)) (pu:=(601/160:ℝ)) (tl:=(15/32:ℝ)) (tu:=(31/64:ℝ))
    (A:=(6059271/5000000:ℝ)) (B:=(10038863/5000000:ℝ)) (CL:=(6698701/5000000:ℝ)) (CU:=(3360079/2500000:ℝ))
    (K:=(3255591/2500000:ℝ)) (L:=(580727/10000000:ℝ)) (U:=(72579/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20580727/10000000:ℝ)) (X:=(6059271/5000000:ℝ))
        (by norm_num) 160 601 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6059271 5000000 20580727 10000000 601 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (580727/10000000:ℝ)+2=(20580727/10000000:ℝ) by norm_num, show 1/(601/160:ℝ)=(160/601:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(15/32:ℝ)) (X:=(580727/10000000:ℝ))
        (by norm_num) 601 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 580727 10000000 15 32 160 601 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5072579/5000000:ℝ)) (X:=(10038863/10000000:ℝ))
        (by norm_num) (by norm_num) 320 1189 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5072579 5000000 10038863 10000000 320 1189 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(72579/10000000:ℝ)=(5072579/5000000:ℝ) by norm_num, show 1/(1189/320:ℝ)=(320/1189:ℝ) by norm_num]
    rw [show (10038863/5000000:ℝ)=2*(10038863/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(17/64:ℝ)) (X:=(72579/10000000:ℝ))
        (by norm_num) (by norm_num) 1189 320 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 17 64 72579 10000000 1189 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(15/32:ℝ))/2=(17/64:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(6698701/5000000:ℝ))
        (by norm_num) 160 601 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6698701 5000000 3 1 601 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(601/160:ℝ)=(160/601:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(3360079/2500000:ℝ))
        (by norm_num) (by norm_num) 320 1189 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 3360079 2500000 320 1189 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(1189/320:ℝ)=(320/1189:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_26 {p t : ℝ}
    (ha : (147/40:ℝ)≤p) (hb : p≤(1189/320:ℝ)) (hc : (15/32:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(147/40:ℝ)) (pu:=(1189/320:ℝ)) (tl:=(15/32:ℝ)) (tu:=(1/2:ℝ))
    (A:=(12146911/10000000:ℝ)) (B:=(2008291/1000000:ℝ)) (CL:=(13440313/10000000:ℝ)) (CU:=(13484317/10000000:ℝ))
    (K:=(1612501/1250000:ℝ)) (L:=(3743/62500:ℝ)) (U:=(38297/5000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(128743/62500:ℝ)) (X:=(12146911/10000000:ℝ))
        (by norm_num) 320 1189 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12146911 10000000 128743 62500 1189 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (3743/62500:ℝ)+2=(128743/62500:ℝ) by norm_num, show 1/(1189/320:ℝ)=(320/1189:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(15/32:ℝ)) (X:=(3743/62500:ℝ))
        (by norm_num) 1189 320 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3743 62500 15 32 320 1189 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(2538297/2500000:ℝ)) (X:=(2008291/2000000:ℝ))
        (by norm_num) (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2538297 2500000 2008291 2000000 40 147 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(38297/5000000:ℝ)=(2538297/2500000:ℝ) by norm_num, show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    rw [show (2008291/1000000:ℝ)=2*(2008291/2000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(17/64:ℝ)) (X:=(38297/5000000:ℝ))
        (by norm_num) (by norm_num) 147 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 17 64 38297 5000000 147 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(15/32:ℝ))/2=(17/64:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13440313/10000000:ℝ))
        (by norm_num) 320 1189 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13440313 10000000 3 1 1189 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(1189/320:ℝ)=(320/1189:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(13484317/10000000:ℝ))
        (by norm_num) (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 13484317 10000000 40 147 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_27 {p t : ℝ}
    (ha : (147/40:ℝ)≤p) (hb : p≤(601/160:ℝ)) (hc : (7/16:ℝ)≤t) (hd : t≤(15/32:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(147/40:ℝ)) (pu:=(601/160:ℝ)) (tl:=(7/16:ℝ)) (tu:=(15/32:ℝ))
    (A:=(1209771/1000000:ℝ)) (B:=(10051079/5000000:ℝ)) (CL:=(6698701/5000000:ℝ)) (CU:=(13484317/10000000:ℝ))
    (K:=(1612501/1250000:ℝ)) (L:=(448149/10000000:ℝ)) (U:=(47249/5000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20448149/10000000:ℝ)) (X:=(1209771/1000000:ℝ))
        (by norm_num) 160 601 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1209771 1000000 20448149 10000000 601 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (448149/10000000:ℝ)+2=(20448149/10000000:ℝ) by norm_num, show 1/(601/160:ℝ)=(160/601:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(7/16:ℝ)) (X:=(448149/10000000:ℝ))
        (by norm_num) 601 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 448149 10000000 7 16 160 601 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(2547249/2500000:ℝ)) (X:=(10051079/10000000:ℝ))
        (by norm_num) (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2547249 2500000 10051079 10000000 40 147 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(47249/5000000:ℝ)=(2547249/2500000:ℝ) by norm_num, show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    rw [show (10051079/5000000:ℝ)=2*(10051079/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(9/32:ℝ)) (X:=(47249/5000000:ℝ))
        (by norm_num) (by norm_num) 147 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 9 32 47249 5000000 147 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(7/16:ℝ))/2=(9/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(6698701/5000000:ℝ))
        (by norm_num) 160 601 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6698701 5000000 3 1 601 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(601/160:ℝ)=(160/601:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(13484317/10000000:ℝ))
        (by norm_num) (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 13484317 10000000 40 147 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_28 {p t : ℝ}
    (ha : (601/160:ℝ)≤p) (hb : p≤(307/80:ℝ)) (hc : (3/8:ℝ)≤t) (hd : t≤(7/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(601/160:ℝ)) (pu:=(307/80:ℝ)) (tl:=(3/8:ℝ)) (tu:=(7/16:ℝ))
    (A:=(12015699/10000000:ℝ)) (B:=(1258351/625000:ℝ)) (CL:=(2662939/2000000:ℝ)) (CU:=(2679481/2000000:ℝ))
    (K:=(6572371/5000000:ℝ)) (L:=(115961/5000000:ℝ)) (U:=(12663/1000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(10115961/5000000:ℝ)) (X:=(12015699/10000000:ℝ))
        (by norm_num) 80 307 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12015699 10000000 10115961 5000000 307 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (115961/5000000:ℝ)+2=(10115961/5000000:ℝ) by norm_num, show 1/(307/80:ℝ)=(80/307:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3/8:ℝ)) (X:=(115961/5000000:ℝ))
        (by norm_num) 307 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 115961 5000000 3 8 80 307 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(512663/500000:ℝ)) (X:=(1258351/1250000:ℝ))
        (by norm_num) (by norm_num) 160 601 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 512663 500000 1258351 1250000 160 601 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(12663/1000000:ℝ)=(512663/500000:ℝ) by norm_num, show 1/(601/160:ℝ)=(160/601:ℝ) by norm_num]
    rw [show (1258351/625000:ℝ)=2*(1258351/1250000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(5/16:ℝ)) (X:=(12663/1000000:ℝ))
        (by norm_num) (by norm_num) 601 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5 16 12663 1000000 601 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(3/8:ℝ))/2=(5/16:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(2662939/2000000:ℝ))
        (by norm_num) 80 307 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2662939 2000000 3 1 307 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(307/80:ℝ)=(80/307:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(2679481/2000000:ℝ))
        (by norm_num) (by norm_num) 160 601 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 2679481 2000000 160 601 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(601/160:ℝ)=(160/601:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_29 {p t : ℝ}
    (ha : (147/40:ℝ)≤p) (hb : p≤(601/160:ℝ)) (hc : (3/8:ℝ)≤t) (hd : t≤(7/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(147/40:ℝ)) (pu:=(601/160:ℝ)) (tl:=(3/8:ℝ)) (tu:=(7/16:ℝ))
    (A:=(12066573/10000000:ℝ)) (B:=(10074991/5000000:ℝ)) (CL:=(6698701/5000000:ℝ)) (CU:=(13484317/10000000:ℝ))
    (K:=(1612501/1250000:ℝ)) (L:=(251161/10000000:ℝ)) (U:=(139181/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20251161/10000000:ℝ)) (X:=(12066573/10000000:ℝ))
        (by norm_num) 160 601 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12066573 10000000 20251161 10000000 601 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (251161/10000000:ℝ)+2=(20251161/10000000:ℝ) by norm_num, show 1/(601/160:ℝ)=(160/601:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3/8:ℝ)) (X:=(251161/10000000:ℝ))
        (by norm_num) 601 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 251161 10000000 3 8 160 601 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5139181/5000000:ℝ)) (X:=(10074991/10000000:ℝ))
        (by norm_num) (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5139181 5000000 10074991 10000000 40 147 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(139181/10000000:ℝ)=(5139181/5000000:ℝ) by norm_num, show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    rw [show (10074991/5000000:ℝ)=2*(10074991/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(5/16:ℝ)) (X:=(139181/10000000:ℝ))
        (by norm_num) (by norm_num) 147 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5 16 139181 10000000 147 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(3/8:ℝ))/2=(5/16:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(6698701/5000000:ℝ))
        (by norm_num) 160 601 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6698701 5000000 3 1 601 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(601/160:ℝ)=(160/601:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(13484317/10000000:ℝ))
        (by norm_num) (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 13484317 10000000 40 147 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_30 {p t : ℝ}
    (ha : (307/80:ℝ)≤p) (hb : p≤(4:ℝ)) (hc : (5/16:ℝ)≤t) (hd : t≤(3/8:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(307/80:ℝ)) (pu:=(4:ℝ)) (tl:=(5/16:ℝ)) (tu:=(3/8:ℝ))
    (A:=(11906221/10000000:ℝ)) (B:=(10085519/5000000:ℝ)) (CL:=(13160739/10000000:ℝ)) (CU:=(6657349/5000000:ℝ))
    (K:=(836847/625000:ℝ)) (L:=(47683/5000000:ℝ)) (U:=(166087/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(10047683/5000000:ℝ)) (X:=(11906221/10000000:ℝ))
        (by norm_num) 1 4 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 11906221 10000000 10047683 5000000 4 1 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (47683/5000000:ℝ)+2=(10047683/5000000:ℝ) by norm_num, show 1/(4:ℝ)=(1/4:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(5/16:ℝ)) (X:=(47683/5000000:ℝ))
        (by norm_num) 4 1 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 47683 5000000 5 16 1 4 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5166087/5000000:ℝ)) (X:=(10085519/10000000:ℝ))
        (by norm_num) (by norm_num) 80 307 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5166087 5000000 10085519 10000000 80 307 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(166087/10000000:ℝ)=(5166087/5000000:ℝ) by norm_num, show 1/(307/80:ℝ)=(80/307:ℝ) by norm_num]
    rw [show (10085519/5000000:ℝ)=2*(10085519/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(11/32:ℝ)) (X:=(166087/10000000:ℝ))
        (by norm_num) (by norm_num) 307 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 11 32 166087 10000000 307 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(5/16:ℝ))/2=(11/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13160739/10000000:ℝ))
        (by norm_num) 1 4 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13160739 10000000 3 1 4 1 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(4:ℝ)=(1/4:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(6657349/5000000:ℝ))
        (by norm_num) (by norm_num) 80 307 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 6657349 5000000 80 307 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(307/80:ℝ)=(80/307:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_31 {p t : ℝ}
    (ha : (307/80:ℝ)≤p) (hb : p≤(4:ℝ)) (hc : (1/4:ℝ)≤t) (hd : t≤(5/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(307/80:ℝ)) (pu:=(4:ℝ)) (tl:=(1/4:ℝ)) (tu:=(5/16:ℝ))
    (A:=(743617/625000:ℝ)) (B:=(1264857/625000:ℝ)) (CL:=(13160739/10000000:ℝ)) (CU:=(6657349/5000000:ℝ))
    (K:=(836847/625000:ℝ)) (L:=(39061/10000000:ℝ)) (U:=(9277/400000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20039061/10000000:ℝ)) (X:=(743617/625000:ℝ))
        (by norm_num) 1 4 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 743617 625000 20039061 10000000 4 1 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (39061/10000000:ℝ)+2=(20039061/10000000:ℝ) by norm_num, show 1/(4:ℝ)=(1/4:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(1/4:ℝ)) (X:=(39061/10000000:ℝ))
        (by norm_num) 4 1 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 39061 10000000 1 4 1 4 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(209277/200000:ℝ)) (X:=(1264857/1250000:ℝ))
        (by norm_num) (by norm_num) 80 307 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 209277 200000 1264857 1250000 80 307 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(9277/400000:ℝ)=(209277/200000:ℝ) by norm_num, show 1/(307/80:ℝ)=(80/307:ℝ) by norm_num]
    rw [show (1264857/625000:ℝ)=2*(1264857/1250000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3/8:ℝ)) (X:=(9277/400000:ℝ))
        (by norm_num) (by norm_num) 307 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 8 9277 400000 307 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(1/4:ℝ))/2=(3/8:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13160739/10000000:ℝ))
        (by norm_num) 1 4 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13160739 10000000 3 1 4 1 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(4:ℝ)=(1/4:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(6657349/5000000:ℝ))
        (by norm_num) (by norm_num) 80 307 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 6657349 5000000 80 307 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(307/80:ℝ)=(80/307:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_32 {p t : ℝ}
    (ha : (147/40:ℝ)≤p) (hb : p≤(307/80:ℝ)) (hc : (5/16:ℝ)≤t) (hd : t≤(3/8:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(147/40:ℝ)) (pu:=(307/80:ℝ)) (tl:=(5/16:ℝ)) (tu:=(3/8:ℝ))
    (A:=(11997597/10000000:ℝ)) (B:=(2526501/1250000:ℝ)) (CL:=(2662939/2000000:ℝ)) (CU:=(13484317/10000000:ℝ))
    (K:=(1612501/1250000:ℝ)) (L:=(14401/1250000:ℝ)) (U:=(98779/5000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(2514401/1250000:ℝ)) (X:=(11997597/10000000:ℝ))
        (by norm_num) 80 307 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 11997597 10000000 2514401 1250000 307 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (14401/1250000:ℝ)+2=(2514401/1250000:ℝ) by norm_num, show 1/(307/80:ℝ)=(80/307:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(5/16:ℝ)) (X:=(14401/1250000:ℝ))
        (by norm_num) 307 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14401 1250000 5 16 80 307 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(2598779/2500000:ℝ)) (X:=(2526501/2500000:ℝ))
        (by norm_num) (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2598779 2500000 2526501 2500000 40 147 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(98779/5000000:ℝ)=(2598779/2500000:ℝ) by norm_num, show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    rw [show (2526501/1250000:ℝ)=2*(2526501/2500000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(11/32:ℝ)) (X:=(98779/5000000:ℝ))
        (by norm_num) (by norm_num) 147 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 11 32 98779 5000000 147 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(5/16:ℝ))/2=(11/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(2662939/2000000:ℝ))
        (by norm_num) 80 307 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2662939 2000000 3 1 307 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(307/80:ℝ)=(80/307:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(13484317/10000000:ℝ))
        (by norm_num) (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 13484317 10000000 40 147 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_33 {p t : ℝ}
    (ha : (147/40:ℝ)≤p) (hb : p≤(307/80:ℝ)) (hc : (1/4:ℝ)≤t) (hd : t≤(5/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(147/40:ℝ)) (pu:=(307/80:ℝ)) (tl:=(1/4:ℝ)) (tu:=(5/16:ℝ))
    (A:=(2996821/2500000:ℝ)) (B:=(5072593/2500000:ℝ)) (CL:=(2662939/2000000:ℝ)) (CU:=(13484317/10000000:ℝ))
    (K:=(1612501/1250000:ℝ)) (L:=(48931/10000000:ℝ)) (U:=(271999/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20048931/10000000:ℝ)) (X:=(2996821/2500000:ℝ))
        (by norm_num) 80 307 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2996821 2500000 20048931 10000000 307 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (48931/10000000:ℝ)+2=(20048931/10000000:ℝ) by norm_num, show 1/(307/80:ℝ)=(80/307:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(1/4:ℝ)) (X:=(48931/10000000:ℝ))
        (by norm_num) 307 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 48931 10000000 1 4 80 307 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5271999/5000000:ℝ)) (X:=(5072593/5000000:ℝ))
        (by norm_num) (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5271999 5000000 5072593 5000000 40 147 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(271999/10000000:ℝ)=(5271999/5000000:ℝ) by norm_num, show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    rw [show (5072593/2500000:ℝ)=2*(5072593/5000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3/8:ℝ)) (X:=(271999/10000000:ℝ))
        (by norm_num) (by norm_num) 147 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 8 271999 10000000 147 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(1/4:ℝ))/2=(3/8:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(2662939/2000000:ℝ))
        (by norm_num) 80 307 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2662939 2000000 3 1 307 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(307/80:ℝ)=(80/307:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(13484317/10000000:ℝ))
        (by norm_num) (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 13484317 10000000 40 147 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_34 {p t : ℝ}
    (ha : (1163/320:ℝ)≤p) (hb : p≤(147/40:ℝ)) (hc : (15/32:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(1163/320:ℝ)) (pu:=(147/40:ℝ)) (tl:=(15/32:ℝ)) (tu:=(1/2:ℝ))
    (A:=(190251/156250:ℝ)) (B:=(401769/200000:ℝ)) (CL:=(6742157/5000000:ℝ)) (CU:=(13529451/10000000:ℝ))
    (K:=(12777671/10000000:ℝ)) (L:=(617601/10000000:ℝ)) (U:=(1263/156250:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20617601/10000000:ℝ)) (X:=(190251/156250:ℝ))
        (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 190251 156250 20617601 10000000 147 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (617601/10000000:ℝ)+2=(20617601/10000000:ℝ) by norm_num, show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(15/32:ℝ)) (X:=(617601/10000000:ℝ))
        (by norm_num) 147 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 617601 10000000 15 32 40 147 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(79388/78125:ℝ)) (X:=(401769/400000:ℝ))
        (by norm_num) (by norm_num) 320 1163 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 79388 78125 401769 400000 320 1163 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(1263/156250:ℝ)=(79388/78125:ℝ) by norm_num, show 1/(1163/320:ℝ)=(320/1163:ℝ) by norm_num]
    rw [show (401769/200000:ℝ)=2*(401769/400000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(17/64:ℝ)) (X:=(1263/156250:ℝ))
        (by norm_num) (by norm_num) 1163 320 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 17 64 1263 156250 1163 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(15/32:ℝ))/2=(17/64:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(6742157/5000000:ℝ))
        (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6742157 5000000 3 1 147 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(13529451/10000000:ℝ))
        (by norm_num) (by norm_num) 320 1163 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 13529451 10000000 320 1163 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(1163/320:ℝ)=(320/1163:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_35 {p t : ℝ}
    (ha : (115/32:ℝ)≤p) (hb : p≤(1163/320:ℝ)) (hc : (15/32:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(115/32:ℝ)) (pu:=(1163/320:ℝ)) (tl:=(15/32:ℝ)) (tu:=(1/2:ℝ))
    (A:=(6103017/5000000:ℝ)) (B:=(5023593/2500000:ℝ)) (CL:=(1691181/1250000:ℝ)) (CU:=(6787881/5000000:ℝ))
    (K:=(6327677/5000000:ℝ)) (L:=(636907/10000000:ℝ)) (U:=(17061/2000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20636907/10000000:ℝ)) (X:=(6103017/5000000:ℝ))
        (by norm_num) 320 1163 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6103017 5000000 20636907 10000000 1163 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (636907/10000000:ℝ)+2=(20636907/10000000:ℝ) by norm_num, show 1/(1163/320:ℝ)=(320/1163:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(15/32:ℝ)) (X:=(636907/10000000:ℝ))
        (by norm_num) 1163 320 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 636907 10000000 15 32 320 1163 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(1017061/1000000:ℝ)) (X:=(5023593/5000000:ℝ))
        (by norm_num) (by norm_num) 32 115 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1017061 1000000 5023593 5000000 32 115 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(17061/2000000:ℝ)=(1017061/1000000:ℝ) by norm_num, show 1/(115/32:ℝ)=(32/115:ℝ) by norm_num]
    rw [show (5023593/2500000:ℝ)=2*(5023593/5000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(17/64:ℝ)) (X:=(17061/2000000:ℝ))
        (by norm_num) (by norm_num) 115 32 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 17 64 17061 2000000 115 32 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(15/32:ℝ))/2=(17/64:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(1691181/1250000:ℝ))
        (by norm_num) 320 1163 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1691181 1250000 3 1 1163 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(1163/320:ℝ)=(320/1163:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(6787881/5000000:ℝ))
        (by norm_num) (by norm_num) 32 115 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 6787881 5000000 32 115 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(115/32:ℝ)=(32/115:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_36 {p t : ℝ}
    (ha : (115/32:ℝ)≤p) (hb : p≤(147/40:ℝ)) (hc : (7/16:ℝ)≤t) (hd : t≤(15/32:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(115/32:ℝ)) (pu:=(147/40:ℝ)) (tl:=(7/16:ℝ)) (tu:=(15/32:ℝ))
    (A:=(6076891/5000000:ℝ)) (B:=(2011573/1000000:ℝ)) (CL:=(6742157/5000000:ℝ)) (CU:=(6787881/5000000:ℝ))
    (K:=(6327677/5000000:ℝ)) (L:=(119821/2500000:ℝ)) (U:=(104757/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(5119821/2500000:ℝ)) (X:=(6076891/5000000:ℝ))
        (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6076891 5000000 5119821 2500000 147 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (119821/2500000:ℝ)+2=(5119821/2500000:ℝ) by norm_num, show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(7/16:ℝ)) (X:=(119821/2500000:ℝ))
        (by norm_num) 147 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 119821 2500000 7 16 40 147 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5104757/5000000:ℝ)) (X:=(2011573/2000000:ℝ))
        (by norm_num) (by norm_num) 32 115 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5104757 5000000 2011573 2000000 32 115 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(104757/10000000:ℝ)=(5104757/5000000:ℝ) by norm_num, show 1/(115/32:ℝ)=(32/115:ℝ) by norm_num]
    rw [show (2011573/1000000:ℝ)=2*(2011573/2000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(9/32:ℝ)) (X:=(104757/10000000:ℝ))
        (by norm_num) (by norm_num) 115 32 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 9 32 104757 10000000 115 32 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(7/16:ℝ))/2=(9/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(6742157/5000000:ℝ))
        (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6742157 5000000 3 1 147 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(6787881/5000000:ℝ))
        (by norm_num) (by norm_num) 32 115 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 6787881 5000000 32 115 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(115/32:ℝ)=(32/115:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_37 {p t : ℝ}
    (ha : (1137/320:ℝ)≤p) (hb : p≤(115/32:ℝ)) (hc : (15/32:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(1137/320:ℝ)) (pu:=(115/32:ℝ)) (tl:=(15/32:ℝ)) (tu:=(1/2:ℝ))
    (A:=(6118427/5000000:ℝ)) (B:=(10050351/5000000:ℝ)) (CL:=(13575759/10000000:ℝ)) (CU:=(106432/78125:ℝ))
    (K:=(12533059/10000000:ℝ)) (L:=(656817/10000000:ℝ)) (U:=(3601/400000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20656817/10000000:ℝ)) (X:=(6118427/5000000:ℝ))
        (by norm_num) 32 115 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6118427 5000000 20656817 10000000 115 32 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (656817/10000000:ℝ)+2=(20656817/10000000:ℝ) by norm_num, show 1/(115/32:ℝ)=(32/115:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(15/32:ℝ)) (X:=(656817/10000000:ℝ))
        (by norm_num) 115 32 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 656817 10000000 15 32 32 115 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(203601/200000:ℝ)) (X:=(10050351/10000000:ℝ))
        (by norm_num) (by norm_num) 320 1137 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 203601 200000 10050351 10000000 320 1137 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(3601/400000:ℝ)=(203601/200000:ℝ) by norm_num, show 1/(1137/320:ℝ)=(320/1137:ℝ) by norm_num]
    rw [show (10050351/5000000:ℝ)=2*(10050351/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(17/64:ℝ)) (X:=(3601/400000:ℝ))
        (by norm_num) (by norm_num) 1137 320 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 17 64 3601 400000 1137 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(15/32:ℝ))/2=(17/64:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13575759/10000000:ℝ))
        (by norm_num) 32 115 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13575759 10000000 3 1 115 32 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(115/32:ℝ)=(32/115:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(106432/78125:ℝ))
        (by norm_num) (by norm_num) 320 1137 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 106432 78125 320 1137 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(1137/320:ℝ)=(320/1137:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_38 {p t : ℝ}
    (ha : (281/80:ℝ)≤p) (hb : p≤(1137/320:ℝ)) (hc : (15/32:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(281/80:ℝ)) (pu:=(1137/320:ℝ)) (tl:=(15/32:ℝ)) (tu:=(1/2:ℝ))
    (A:=(153357/125000:ℝ)) (B:=(5026867/2500000:ℝ)) (CL:=(13623293/10000000:ℝ)) (CU:=(6836051/5000000:ℝ))
    (K:=(2482157/2000000:ℝ)) (L:=(677349/10000000:ℝ)) (U:=(47503/5000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20677349/10000000:ℝ)) (X:=(153357/125000:ℝ))
        (by norm_num) 320 1137 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 153357 125000 20677349 10000000 1137 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (677349/10000000:ℝ)+2=(20677349/10000000:ℝ) by norm_num, show 1/(1137/320:ℝ)=(320/1137:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(15/32:ℝ)) (X:=(677349/10000000:ℝ))
        (by norm_num) 1137 320 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 677349 10000000 15 32 320 1137 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(2547503/2500000:ℝ)) (X:=(5026867/5000000:ℝ))
        (by norm_num) (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2547503 2500000 5026867 5000000 80 281 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(47503/5000000:ℝ)=(2547503/2500000:ℝ) by norm_num, show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    rw [show (5026867/2500000:ℝ)=2*(5026867/5000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(17/64:ℝ)) (X:=(47503/5000000:ℝ))
        (by norm_num) (by norm_num) 281 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 17 64 47503 5000000 281 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(15/32:ℝ))/2=(17/64:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13623293/10000000:ℝ))
        (by norm_num) 320 1137 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13623293 10000000 3 1 1137 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(1137/320:ℝ)=(320/1137:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(6836051/5000000:ℝ))
        (by norm_num) (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 6836051 5000000 80 281 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_39 {p t : ℝ}
    (ha : (281/80:ℝ)≤p) (hb : p≤(115/32:ℝ)) (hc : (7/16:ℝ)≤t) (hd : t≤(15/32:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(281/80:ℝ)) (pu:=(115/32:ℝ)) (tl:=(7/16:ℝ)) (tu:=(15/32:ℝ))
    (A:=(6106509/5000000:ℝ)) (B:=(10065583/5000000:ℝ)) (CL:=(13575759/10000000:ℝ)) (CU:=(6836051/5000000:ℝ))
    (K:=(2482157/2000000:ℝ)) (L:=(256291/5000000:ℝ)) (U:=(11613/1000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(10256291/5000000:ℝ)) (X:=(6106509/5000000:ℝ))
        (by norm_num) 32 115 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6106509 5000000 10256291 5000000 115 32 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (256291/5000000:ℝ)+2=(10256291/5000000:ℝ) by norm_num, show 1/(115/32:ℝ)=(32/115:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(7/16:ℝ)) (X:=(256291/5000000:ℝ))
        (by norm_num) 115 32 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 256291 5000000 7 16 32 115 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(511613/500000:ℝ)) (X:=(10065583/10000000:ℝ))
        (by norm_num) (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 511613 500000 10065583 10000000 80 281 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(11613/1000000:ℝ)=(511613/500000:ℝ) by norm_num, show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    rw [show (10065583/5000000:ℝ)=2*(10065583/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(9/32:ℝ)) (X:=(11613/1000000:ℝ))
        (by norm_num) (by norm_num) 281 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 9 32 11613 1000000 281 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(7/16:ℝ))/2=(9/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13575759/10000000:ℝ))
        (by norm_num) 32 115 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13575759 10000000 3 1 115 32 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(115/32:ℝ)=(32/115:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(6836051/5000000:ℝ))
        (by norm_num) (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 6836051 5000000 80 281 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_40 {p t : ℝ}
    (ha : (115/32:ℝ)≤p) (hb : p≤(147/40:ℝ)) (hc : (3/8:ℝ)≤t) (hd : t≤(7/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(115/32:ℝ)) (pu:=(147/40:ℝ)) (tl:=(3/8:ℝ)) (tu:=(7/16:ℝ))
    (A:=(1515023/1250000:ℝ)) (B:=(2521053/1250000:ℝ)) (CL:=(6742157/5000000:ℝ)) (CU:=(6787881/5000000:ℝ))
    (K:=(6327677/5000000:ℝ)) (L:=(67999/2500000:ℝ)) (U:=(6119/400000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(5067999/2500000:ℝ)) (X:=(1515023/1250000:ℝ))
        (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1515023 1250000 5067999 2500000 147 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (67999/2500000:ℝ)+2=(5067999/2500000:ℝ) by norm_num, show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3/8:ℝ)) (X:=(67999/2500000:ℝ))
        (by norm_num) 147 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 67999 2500000 3 8 40 147 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(206119/200000:ℝ)) (X:=(2521053/2500000:ℝ))
        (by norm_num) (by norm_num) 32 115 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 206119 200000 2521053 2500000 32 115 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(6119/400000:ℝ)=(206119/200000:ℝ) by norm_num, show 1/(115/32:ℝ)=(32/115:ℝ) by norm_num]
    rw [show (2521053/1250000:ℝ)=2*(2521053/2500000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(5/16:ℝ)) (X:=(6119/400000:ℝ))
        (by norm_num) (by norm_num) 115 32 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5 16 6119 400000 115 32 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(3/8:ℝ))/2=(5/16:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(6742157/5000000:ℝ))
        (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6742157 5000000 3 1 147 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(6787881/5000000:ℝ))
        (by norm_num) (by norm_num) 32 115 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 6787881 5000000 32 115 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(115/32:ℝ)=(32/115:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_41 {p t : ℝ}
    (ha : (281/80:ℝ)≤p) (hb : p≤(115/32:ℝ)) (hc : (3/8:ℝ)≤t) (hd : t≤(7/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(281/80:ℝ)) (pu:=(115/32:ℝ)) (tl:=(3/8:ℝ)) (tu:=(7/16:ℝ))
    (A:=(6088379/5000000:ℝ)) (B:=(630913/312500:ℝ)) (CL:=(13575759/10000000:ℝ)) (CU:=(6836051/5000000:ℝ))
    (K:=(2482157/2000000:ℝ)) (L:=(294559/10000000:ℝ)) (U:=(168137/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20294559/10000000:ℝ)) (X:=(6088379/5000000:ℝ))
        (by norm_num) 32 115 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6088379 5000000 20294559 10000000 115 32 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (294559/10000000:ℝ)+2=(20294559/10000000:ℝ) by norm_num, show 1/(115/32:ℝ)=(32/115:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3/8:ℝ)) (X:=(294559/10000000:ℝ))
        (by norm_num) 115 32 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 294559 10000000 3 8 32 115 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5168137/5000000:ℝ)) (X:=(630913/625000:ℝ))
        (by norm_num) (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5168137 5000000 630913 625000 80 281 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(168137/10000000:ℝ)=(5168137/5000000:ℝ) by norm_num, show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    rw [show (630913/312500:ℝ)=2*(630913/625000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(5/16:ℝ)) (X:=(168137/10000000:ℝ))
        (by norm_num) (by norm_num) 281 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5 16 168137 10000000 281 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(3/8:ℝ))/2=(5/16:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13575759/10000000:ℝ))
        (by norm_num) 32 115 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13575759 10000000 3 1 115 32 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(115/32:ℝ)=(32/115:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(6836051/5000000:ℝ))
        (by norm_num) (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 6836051 5000000 80 281 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_42 {p t : ℝ}
    (ha : (1111/320:ℝ)≤p) (hb : p≤(281/80:ℝ)) (hc : (15/32:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(1111/320:ℝ)) (pu:=(281/80:ℝ)) (tl:=(15/32:ℝ)) (tu:=(1/2:ℝ))
    (A:=(12301189/10000000:ℝ)) (B:=(10057351/5000000:ℝ)) (CL:=(13672099/10000000:ℝ)) (CU:=(13722231/10000000:ℝ))
    (K:=(2457707/2000000:ℝ)) (L:=(349261/5000000:ℝ)) (U:=(100263/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(10349261/5000000:ℝ)) (X:=(12301189/10000000:ℝ))
        (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12301189 10000000 10349261 5000000 281 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (349261/5000000:ℝ)+2=(10349261/5000000:ℝ) by norm_num, show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(15/32:ℝ)) (X:=(349261/5000000:ℝ))
        (by norm_num) 281 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 349261 5000000 15 32 80 281 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5100263/5000000:ℝ)) (X:=(10057351/10000000:ℝ))
        (by norm_num) (by norm_num) 320 1111 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5100263 5000000 10057351 10000000 320 1111 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(100263/10000000:ℝ)=(5100263/5000000:ℝ) by norm_num, show 1/(1111/320:ℝ)=(320/1111:ℝ) by norm_num]
    rw [show (10057351/5000000:ℝ)=2*(10057351/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(17/64:ℝ)) (X:=(100263/10000000:ℝ))
        (by norm_num) (by norm_num) 1111 320 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 17 64 100263 10000000 1111 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(15/32:ℝ))/2=(17/64:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13672099/10000000:ℝ))
        (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13672099 10000000 3 1 281 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(13722231/10000000:ℝ))
        (by norm_num) (by norm_num) 320 1111 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 13722231 10000000 320 1111 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(1111/320:ℝ)=(320/1111:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_43 {p t : ℝ}
    (ha : (549/160:ℝ)≤p) (hb : p≤(1111/320:ℝ)) (hc : (15/32:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(549/160:ℝ)) (pu:=(1111/320:ℝ)) (tl:=(15/32:ℝ)) (tu:=(1/2:ℝ))
    (A:=(6167391/5000000:ℝ)) (B:=(10061219/5000000:ℝ)) (CL:=(3430557/2500000:ℝ)) (CU:=(13773737/10000000:ℝ))
    (K:=(12166309/10000000:ℝ)) (L:=(360179/5000000:ℝ)) (U:=(105811/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(10360179/5000000:ℝ)) (X:=(6167391/5000000:ℝ))
        (by norm_num) 320 1111 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6167391 5000000 10360179 5000000 1111 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (360179/5000000:ℝ)+2=(10360179/5000000:ℝ) by norm_num, show 1/(1111/320:ℝ)=(320/1111:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(15/32:ℝ)) (X:=(360179/5000000:ℝ))
        (by norm_num) 1111 320 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 360179 5000000 15 32 320 1111 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5105811/5000000:ℝ)) (X:=(10061219/10000000:ℝ))
        (by norm_num) (by norm_num) 160 549 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5105811 5000000 10061219 10000000 160 549 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(105811/10000000:ℝ)=(5105811/5000000:ℝ) by norm_num, show 1/(549/160:ℝ)=(160/549:ℝ) by norm_num]
    rw [show (10061219/5000000:ℝ)=2*(10061219/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(17/64:ℝ)) (X:=(105811/10000000:ℝ))
        (by norm_num) (by norm_num) 549 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 17 64 105811 10000000 549 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(15/32:ℝ))/2=(17/64:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(3430557/2500000:ℝ))
        (by norm_num) 320 1111 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3430557 2500000 3 1 1111 320 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(1111/320:ℝ)=(320/1111:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(13773737/10000000:ℝ))
        (by norm_num) (by norm_num) 160 549 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 13773737 10000000 160 549 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(549/160:ℝ)=(160/549:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_44 {p t : ℝ}
    (ha : (549/160:ℝ)≤p) (hb : p≤(281/80:ℝ)) (hc : (7/16:ℝ)≤t) (hd : t≤(15/32:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(549/160:ℝ)) (pu:=(281/80:ℝ)) (tl:=(7/16:ℝ)) (tu:=(15/32:ℝ))
    (A:=(1534461/1250000:ℝ)) (B:=(2014873/1000000:ℝ)) (CL:=(13672099/10000000:ℝ)) (CU:=(13773737/10000000:ℝ))
    (K:=(12166309/10000000:ℝ)) (L:=(274097/5000000:ℝ)) (U:=(128737/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(10274097/5000000:ℝ)) (X:=(1534461/1250000:ℝ))
        (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1534461 1250000 10274097 5000000 281 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (274097/5000000:ℝ)+2=(10274097/5000000:ℝ) by norm_num, show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(7/16:ℝ)) (X:=(274097/5000000:ℝ))
        (by norm_num) 281 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 274097 5000000 7 16 80 281 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5128737/5000000:ℝ)) (X:=(2014873/2000000:ℝ))
        (by norm_num) (by norm_num) 160 549 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5128737 5000000 2014873 2000000 160 549 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(128737/10000000:ℝ)=(5128737/5000000:ℝ) by norm_num, show 1/(549/160:ℝ)=(160/549:ℝ) by norm_num]
    rw [show (2014873/1000000:ℝ)=2*(2014873/2000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(9/32:ℝ)) (X:=(128737/10000000:ℝ))
        (by norm_num) (by norm_num) 549 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 9 32 128737 10000000 549 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(7/16:ℝ))/2=(9/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13672099/10000000:ℝ))
        (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13672099 10000000 3 1 281 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(13773737/10000000:ℝ))
        (by norm_num) (by norm_num) 160 549 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 13773737 10000000 160 549 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(549/160:ℝ)=(160/549:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_45 {p t : ℝ}
    (ha : (67/20:ℝ)≤p) (hb : p≤(549/160:ℝ)) (hc : (15/32:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(67/20:ℝ)) (pu:=(549/160:ℝ)) (tl:=(15/32:ℝ)) (tu:=(1/2:ℝ))
    (A:=(618469/500000:ℝ)) (B:=(5034891/2500000:ℝ)) (CL:=(6886867/5000000:ℝ)) (CU:=(13881113/10000000:ℝ))
    (K:=(11921933/10000000:ℝ)) (L:=(185719/2500000:ℝ)) (U:=(29461/2500000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(5185719/2500000:ℝ)) (X:=(618469/500000:ℝ))
        (by norm_num) 160 549 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 618469 500000 5185719 2500000 549 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (185719/2500000:ℝ)+2=(5185719/2500000:ℝ) by norm_num, show 1/(549/160:ℝ)=(160/549:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(15/32:ℝ)) (X:=(185719/2500000:ℝ))
        (by norm_num) 549 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 185719 2500000 15 32 160 549 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(1279461/1250000:ℝ)) (X:=(5034891/5000000:ℝ))
        (by norm_num) (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1279461 1250000 5034891 5000000 20 67 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(29461/2500000:ℝ)=(1279461/1250000:ℝ) by norm_num, show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    rw [show (5034891/2500000:ℝ)=2*(5034891/5000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(17/64:ℝ)) (X:=(29461/2500000:ℝ))
        (by norm_num) (by norm_num) 67 20 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 17 64 29461 2500000 67 20 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(15/32:ℝ))/2=(17/64:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(6886867/5000000:ℝ))
        (by norm_num) 160 549 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6886867 5000000 3 1 549 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(549/160:ℝ)=(160/549:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(13881113/10000000:ℝ))
        (by norm_num) (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 13881113 10000000 20 67 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_46 {p t : ℝ}
    (ha : (67/20:ℝ)≤p) (hb : p≤(549/160:ℝ)) (hc : (7/16:ℝ)≤t) (hd : t≤(15/32:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(67/20:ℝ)) (pu:=(549/160:ℝ)) (tl:=(7/16:ℝ)) (tu:=(15/32:ℝ))
    (A:=(3085523/2500000:ℝ)) (B:=(2521091/1250000:ℝ)) (CL:=(6886867/5000000:ℝ)) (CU:=(13881113/10000000:ℝ))
    (K:=(11921933/10000000:ℝ)) (L:=(14657/250000:ℝ)) (U:=(142713/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(514657/250000:ℝ)) (X:=(3085523/2500000:ℝ))
        (by norm_num) 160 549 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3085523 2500000 514657 250000 549 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (14657/250000:ℝ)+2=(514657/250000:ℝ) by norm_num, show 1/(549/160:ℝ)=(160/549:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(7/16:ℝ)) (X:=(14657/250000:ℝ))
        (by norm_num) 549 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14657 250000 7 16 160 549 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5142713/5000000:ℝ)) (X:=(2521091/2500000:ℝ))
        (by norm_num) (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5142713 5000000 2521091 2500000 20 67 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(142713/10000000:ℝ)=(5142713/5000000:ℝ) by norm_num, show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    rw [show (2521091/1250000:ℝ)=2*(2521091/2500000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(9/32:ℝ)) (X:=(142713/10000000:ℝ))
        (by norm_num) (by norm_num) 67 20 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 9 32 142713 10000000 67 20 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(7/16:ℝ))/2=(9/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(6886867/5000000:ℝ))
        (by norm_num) 160 549 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6886867 5000000 3 1 549 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(549/160:ℝ)=(160/549:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(13881113/10000000:ℝ))
        (by norm_num) (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 13881113 10000000 20 67 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_47 {p t : ℝ}
    (ha : (549/160:ℝ)≤p) (hb : p≤(281/80:ℝ)) (hc : (3/8:ℝ)≤t) (hd : t≤(7/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(549/160:ℝ)) (pu:=(281/80:ℝ)) (tl:=(3/8:ℝ)) (tu:=(7/16:ℝ))
    (A:=(12236549/10000000:ℝ)) (B:=(10106337/5000000:ℝ)) (CL:=(13672099/10000000:ℝ)) (CU:=(13773737/10000000:ℝ))
    (K:=(12166309/10000000:ℝ)) (L:=(159497/5000000:ℝ)) (U:=(92401/5000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(10159497/5000000:ℝ)) (X:=(12236549/10000000:ℝ))
        (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12236549 10000000 10159497 5000000 281 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (159497/5000000:ℝ)+2=(10159497/5000000:ℝ) by norm_num, show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3/8:ℝ)) (X:=(159497/5000000:ℝ))
        (by norm_num) 281 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 159497 5000000 3 8 80 281 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(2592401/2500000:ℝ)) (X:=(10106337/10000000:ℝ))
        (by norm_num) (by norm_num) 160 549 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2592401 2500000 10106337 10000000 160 549 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(92401/5000000:ℝ)=(2592401/2500000:ℝ) by norm_num, show 1/(549/160:ℝ)=(160/549:ℝ) by norm_num]
    rw [show (10106337/5000000:ℝ)=2*(10106337/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(5/16:ℝ)) (X:=(92401/5000000:ℝ))
        (by norm_num) (by norm_num) 549 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5 16 92401 5000000 549 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(3/8:ℝ))/2=(5/16:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13672099/10000000:ℝ))
        (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13672099 10000000 3 1 281 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(13773737/10000000:ℝ))
        (by norm_num) (by norm_num) 160 549 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 13773737 10000000 160 549 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(549/160:ℝ)=(160/549:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_48 {p t : ℝ}
    (ha : (67/20:ℝ)≤p) (hb : p≤(549/160:ℝ)) (hc : (3/8:ℝ)≤t) (hd : t≤(7/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(67/20:ℝ)) (pu:=(549/160:ℝ)) (tl:=(3/8:ℝ)) (tu:=(7/16:ℝ))
    (A:=(6149919/5000000:ℝ)) (B:=(10119577/5000000:ℝ)) (CL:=(6886867/5000000:ℝ)) (CU:=(13881113/10000000:ℝ))
    (K:=(11921933/10000000:ℝ)) (L:=(21591/625000:ℝ)) (U:=(203119/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(1271591/625000:ℝ)) (X:=(6149919/5000000:ℝ))
        (by norm_num) 160 549 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6149919 5000000 1271591 625000 549 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (21591/625000:ℝ)+2=(1271591/625000:ℝ) by norm_num, show 1/(549/160:ℝ)=(160/549:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3/8:ℝ)) (X:=(21591/625000:ℝ))
        (by norm_num) 549 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 21591 625000 3 8 160 549 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5203119/5000000:ℝ)) (X:=(10119577/10000000:ℝ))
        (by norm_num) (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5203119 5000000 10119577 10000000 20 67 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(203119/10000000:ℝ)=(5203119/5000000:ℝ) by norm_num, show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    rw [show (10119577/5000000:ℝ)=2*(10119577/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(5/16:ℝ)) (X:=(203119/10000000:ℝ))
        (by norm_num) (by norm_num) 67 20 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5 16 203119 10000000 67 20 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(3/8:ℝ))/2=(5/16:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(6886867/5000000:ℝ))
        (by norm_num) 160 549 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6886867 5000000 3 1 549 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(549/160:ℝ)=(160/549:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(13881113/10000000:ℝ))
        (by norm_num) (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 13881113 10000000 20 67 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_49 {p t : ℝ}
    (ha : (281/80:ℝ)≤p) (hb : p≤(147/40:ℝ)) (hc : (5/16:ℝ)≤t) (hd : t≤(3/8:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(281/80:ℝ)) (pu:=(147/40:ℝ)) (tl:=(5/16:ℝ)) (tu:=(3/8:ℝ))
    (A:=(3024631/2500000:ℝ)) (B:=(2026323/1000000:ℝ)) (CL:=(6742157/5000000:ℝ)) (CU:=(6836051/5000000:ℝ))
    (K:=(2482157/2000000:ℝ)) (L:=(69589/5000000:ℝ)) (U:=(234993/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(10069589/5000000:ℝ)) (X:=(3024631/2500000:ℝ))
        (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3024631 2500000 10069589 5000000 147 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (69589/5000000:ℝ)+2=(10069589/5000000:ℝ) by norm_num, show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(5/16:ℝ)) (X:=(69589/5000000:ℝ))
        (by norm_num) 147 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 69589 5000000 5 16 40 147 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5234993/5000000:ℝ)) (X:=(2026323/2000000:ℝ))
        (by norm_num) (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5234993 5000000 2026323 2000000 80 281 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(234993/10000000:ℝ)=(5234993/5000000:ℝ) by norm_num, show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    rw [show (2026323/1000000:ℝ)=2*(2026323/2000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(11/32:ℝ)) (X:=(234993/10000000:ℝ))
        (by norm_num) (by norm_num) 281 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 11 32 234993 10000000 281 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(5/16:ℝ))/2=(11/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(6742157/5000000:ℝ))
        (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6742157 5000000 3 1 147 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(6836051/5000000:ℝ))
        (by norm_num) (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 6836051 5000000 80 281 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_50 {p t : ℝ}
    (ha : (281/80:ℝ)≤p) (hb : p≤(147/40:ℝ)) (hc : (1/4:ℝ)≤t) (hd : t≤(5/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(281/80:ℝ)) (pu:=(147/40:ℝ)) (tl:=(1/4:ℝ)) (tu:=(5/16:ℝ))
    (A:=(483431/400000:ℝ)) (B:=(10177637/5000000:ℝ)) (CL:=(6742157/5000000:ℝ)) (CU:=(6836051/5000000:ℝ))
    (K:=(2482157/2000000:ℝ)) (L:=(30647/5000000:ℝ)) (U:=(318997/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(10030647/5000000:ℝ)) (X:=(483431/400000:ℝ))
        (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 483431 400000 10030647 5000000 147 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (30647/5000000:ℝ)+2=(10030647/5000000:ℝ) by norm_num, show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(1/4:ℝ)) (X:=(30647/5000000:ℝ))
        (by norm_num) 147 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 30647 5000000 1 4 40 147 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5318997/5000000:ℝ)) (X:=(10177637/10000000:ℝ))
        (by norm_num) (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5318997 5000000 10177637 10000000 80 281 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(318997/10000000:ℝ)=(5318997/5000000:ℝ) by norm_num, show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    rw [show (10177637/5000000:ℝ)=2*(10177637/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3/8:ℝ)) (X:=(318997/10000000:ℝ))
        (by norm_num) (by norm_num) 281 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 8 318997 10000000 281 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(1/4:ℝ))/2=(3/8:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(6742157/5000000:ℝ))
        (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6742157 5000000 3 1 147 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(6836051/5000000:ℝ))
        (by norm_num) (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 6836051 5000000 80 281 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_51 {p t : ℝ}
    (ha : (67/20:ℝ)≤p) (hb : p≤(281/80:ℝ)) (hc : (5/16:ℝ)≤t) (hd : t≤(3/8:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(67/20:ℝ)) (pu:=(281/80:ℝ)) (tl:=(5/16:ℝ)) (tu:=(3/8:ℝ))
    (A:=(6105307/5000000:ℝ)) (B:=(2540927/1250000:ℝ)) (CL:=(13672099/10000000:ℝ)) (CU:=(13881113/10000000:ℝ))
    (K:=(11921933/10000000:ℝ)) (L:=(84067/5000000:ℝ)) (U:=(139761/5000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(10084067/5000000:ℝ)) (X:=(6105307/5000000:ℝ))
        (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6105307 5000000 10084067 5000000 281 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (84067/5000000:ℝ)+2=(10084067/5000000:ℝ) by norm_num, show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(5/16:ℝ)) (X:=(84067/5000000:ℝ))
        (by norm_num) 281 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 84067 5000000 5 16 80 281 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(2639761/2500000:ℝ)) (X:=(2540927/2500000:ℝ))
        (by norm_num) (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2639761 2500000 2540927 2500000 20 67 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(139761/5000000:ℝ)=(2639761/2500000:ℝ) by norm_num, show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    rw [show (2540927/1250000:ℝ)=2*(2540927/2500000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(11/32:ℝ)) (X:=(139761/5000000:ℝ))
        (by norm_num) (by norm_num) 67 20 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 11 32 139761 5000000 67 20 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(5/16:ℝ))/2=(11/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13672099/10000000:ℝ))
        (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13672099 10000000 3 1 281 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(13881113/10000000:ℝ))
        (by norm_num) (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 13881113 10000000 20 67 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_52 {p t : ℝ}
    (ha : (67/20:ℝ)≤p) (hb : p≤(281/80:ℝ)) (hc : (1/4:ℝ)≤t) (hd : t≤(5/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(67/20:ℝ)) (pu:=(281/80:ℝ)) (tl:=(1/4:ℝ)) (tu:=(5/16:ℝ))
    (A:=(12194843/10000000:ℝ)) (B:=(1021773/500000:ℝ)) (CL:=(13672099/10000000:ℝ)) (CU:=(13881113/10000000:ℝ))
    (K:=(11921933/10000000:ℝ)) (L:=(76781/10000000:ℝ)) (U:=(93529/2500000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20076781/10000000:ℝ)) (X:=(12194843/10000000:ℝ))
        (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12194843 10000000 20076781 10000000 281 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (76781/10000000:ℝ)+2=(20076781/10000000:ℝ) by norm_num, show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(1/4:ℝ)) (X:=(76781/10000000:ℝ))
        (by norm_num) 281 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 76781 10000000 1 4 80 281 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(1343529/1250000:ℝ)) (X:=(1021773/1000000:ℝ))
        (by norm_num) (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1343529 1250000 1021773 1000000 20 67 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(93529/2500000:ℝ)=(1343529/1250000:ℝ) by norm_num, show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    rw [show (1021773/500000:ℝ)=2*(1021773/1000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3/8:ℝ)) (X:=(93529/2500000:ℝ))
        (by norm_num) (by norm_num) 67 20 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 8 93529 2500000 67 20 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(1/4:ℝ))/2=(3/8:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13672099/10000000:ℝ))
        (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13672099 10000000 3 1 281 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(13881113/10000000:ℝ))
        (by norm_num) (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 13881113 10000000 20 67 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_53 {p t : ℝ}
    (ha : (147/40:ℝ)≤p) (hb : p≤(4:ℝ)) (hc : (1/8:ℝ)≤t) (hd : t≤(1/4:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(147/40:ℝ)) (pu:=(4:ℝ)) (tl:=(1/8:ℝ)) (tu:=(1/4:ℝ))
    (A:=(743277/625000:ℝ)) (B:=(1025221/500000:ℝ)) (CL:=(13160739/10000000:ℝ)) (CU:=(13484317/10000000:ℝ))
    (K:=(1612501/1250000:ℝ)) (L:=(61/250000:ℝ)) (U:=(479287/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(500061/250000:ℝ)) (X:=(743277/625000:ℝ))
        (by norm_num) 1 4 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 743277 625000 500061 250000 4 1 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (61/250000:ℝ)+2=(500061/250000:ℝ) by norm_num, show 1/(4:ℝ)=(1/4:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(1/8:ℝ)) (X:=(61/250000:ℝ))
        (by norm_num) 4 1 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 61 250000 1 8 1 4 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5479287/5000000:ℝ)) (X:=(1025221/1000000:ℝ))
        (by norm_num) (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5479287 5000000 1025221 1000000 40 147 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(479287/10000000:ℝ)=(5479287/5000000:ℝ) by norm_num, show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    rw [show (1025221/500000:ℝ)=2*(1025221/1000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(7/16:ℝ)) (X:=(479287/10000000:ℝ))
        (by norm_num) (by norm_num) 147 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 7 16 479287 10000000 147 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(1/8:ℝ))/2=(7/16:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13160739/10000000:ℝ))
        (by norm_num) 1 4 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13160739 10000000 3 1 4 1 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(4:ℝ)=(1/4:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(13484317/10000000:ℝ))
        (by norm_num) (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 13484317 10000000 40 147 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_54 {p t : ℝ}
    (ha : (147/40:ℝ)≤p) (hb : p≤(4:ℝ)) (hc : (0:ℝ)≤t) (hd : t≤(1/8:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(147/40:ℝ)) (pu:=(4:ℝ)) (tl:=(0:ℝ)) (tu:=(1/8:ℝ))
    (A:=(1189207/1000000:ℝ)) (B:=(5201889/2500000:ℝ)) (CL:=(13160739/10000000:ℝ)) (CU:=(13484317/10000000:ℝ))
    (K:=(1612501/1250000:ℝ)) (L:=(0:ℝ)) (U:=(782917/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(2:ℝ)) (X:=(1189207/1000000:ℝ))
        (by norm_num) 1 4 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1189207 1000000 2 1 4 1 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (0:ℝ)+2=(2:ℝ) by norm_num, show 1/(4:ℝ)=(1/4:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(0:ℝ)) (X:=(0:ℝ))
        (by norm_num) 4 1 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 0 1 0 1 1 4 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5782917/5000000:ℝ)) (X:=(5201889/5000000:ℝ))
        (by norm_num) (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5782917 5000000 5201889 5000000 40 147 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(782917/10000000:ℝ)=(5782917/5000000:ℝ) by norm_num, show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    rw [show (5201889/2500000:ℝ)=2*(5201889/5000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(1/2:ℝ)) (X:=(782917/10000000:ℝ))
        (by norm_num) (by norm_num) 147 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1 2 782917 10000000 147 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(0:ℝ))/2=(1/2:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13160739/10000000:ℝ))
        (by norm_num) 1 4 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13160739 10000000 3 1 4 1 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(4:ℝ)=(1/4:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(13484317/10000000:ℝ))
        (by norm_num) (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 13484317 10000000 40 147 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_55 {p t : ℝ}
    (ha : (281/80:ℝ)≤p) (hb : p≤(147/40:ℝ)) (hc : (1/8:ℝ)≤t) (hd : t≤(1/4:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(281/80:ℝ)) (pu:=(147/40:ℝ)) (tl:=(1/8:ℝ)) (tu:=(1/4:ℝ))
    (A:=(12076503/10000000:ℝ)) (B:=(10300617/5000000:ℝ)) (CL:=(6742157/5000000:ℝ)) (CU:=(6836051/5000000:ℝ))
    (K:=(2482157/2000000:ℝ)) (L:=(4797/10000000:ℝ)) (U:=(548197/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20004797/10000000:ℝ)) (X:=(12076503/10000000:ℝ))
        (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12076503 10000000 20004797 10000000 147 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (4797/10000000:ℝ)+2=(20004797/10000000:ℝ) by norm_num, show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(1/8:ℝ)) (X:=(4797/10000000:ℝ))
        (by norm_num) 147 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 4797 10000000 1 8 40 147 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5548197/5000000:ℝ)) (X:=(10300617/10000000:ℝ))
        (by norm_num) (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5548197 5000000 10300617 10000000 80 281 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(548197/10000000:ℝ)=(5548197/5000000:ℝ) by norm_num, show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    rw [show (10300617/5000000:ℝ)=2*(10300617/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(7/16:ℝ)) (X:=(548197/10000000:ℝ))
        (by norm_num) (by norm_num) 281 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 7 16 548197 10000000 281 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(1/8:ℝ))/2=(7/16:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(6742157/5000000:ℝ))
        (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6742157 5000000 3 1 147 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(6836051/5000000:ℝ))
        (by norm_num) (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 6836051 5000000 80 281 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_56 {p t : ℝ}
    (ha : (67/20:ℝ)≤p) (hb : p≤(281/80:ℝ)) (hc : (1/8:ℝ)≤t) (hd : t≤(1/4:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(67/20:ℝ)) (pu:=(281/80:ℝ)) (tl:=(1/8:ℝ)) (tu:=(1/4:ℝ))
    (A:=(12182713/10000000:ℝ)) (B:=(10358953/5000000:ℝ)) (CL:=(13672099/10000000:ℝ)) (CU:=(13881113/10000000:ℝ))
    (K:=(11921933/10000000:ℝ)) (L:=(6727/10000000:ℝ)) (U:=(313507/5000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20006727/10000000:ℝ)) (X:=(12182713/10000000:ℝ))
        (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12182713 10000000 20006727 10000000 281 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (6727/10000000:ℝ)+2=(20006727/10000000:ℝ) by norm_num, show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(1/8:ℝ)) (X:=(6727/10000000:ℝ))
        (by norm_num) 281 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6727 10000000 1 8 80 281 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(2813507/2500000:ℝ)) (X:=(10358953/10000000:ℝ))
        (by norm_num) (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2813507 2500000 10358953 10000000 20 67 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(313507/5000000:ℝ)=(2813507/2500000:ℝ) by norm_num, show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    rw [show (10358953/5000000:ℝ)=2*(10358953/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(7/16:ℝ)) (X:=(313507/5000000:ℝ))
        (by norm_num) (by norm_num) 67 20 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 7 16 313507 5000000 67 20 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(1/8:ℝ))/2=(7/16:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13672099/10000000:ℝ))
        (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13672099 10000000 3 1 281 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(13881113/10000000:ℝ))
        (by norm_num) (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 13881113 10000000 20 67 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_57 {p t : ℝ}
    (ha : (281/80:ℝ)≤p) (hb : p≤(147/40:ℝ)) (hc : (0:ℝ)≤t) (hd : t≤(1/8:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(281/80:ℝ)) (pu:=(147/40:ℝ)) (tl:=(0:ℝ)) (tu:=(1/8:ℝ))
    (A:=(2415143/2000000:ℝ)) (B:=(1047047/500000:ℝ)) (CL:=(6742157/5000000:ℝ)) (CU:=(6836051/5000000:ℝ))
    (K:=(2482157/2000000:ℝ)) (L:=(0:ℝ)) (U:=(43813/500000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(2:ℝ)) (X:=(2415143/2000000:ℝ))
        (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2415143 2000000 2 1 147 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (0:ℝ)+2=(2:ℝ) by norm_num, show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(0:ℝ)) (X:=(0:ℝ))
        (by norm_num) 147 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 0 1 0 1 40 147 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(293813/250000:ℝ)) (X:=(1047047/1000000:ℝ))
        (by norm_num) (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 293813 250000 1047047 1000000 80 281 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(43813/500000:ℝ)=(293813/250000:ℝ) by norm_num, show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    rw [show (1047047/500000:ℝ)=2*(1047047/1000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(1/2:ℝ)) (X:=(43813/500000:ℝ))
        (by norm_num) (by norm_num) 281 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1 2 43813 500000 281 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(0:ℝ))/2=(1/2:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(6742157/5000000:ℝ))
        (by norm_num) 40 147 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6742157 5000000 3 1 147 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(147/40:ℝ)=(40/147:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(6836051/5000000:ℝ))
        (by norm_num) (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 6836051 5000000 80 281 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_58 {p t : ℝ}
    (ha : (67/20:ℝ)≤p) (hb : p≤(281/80:ℝ)) (hc : (0:ℝ)≤t) (hd : t≤(1/8:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(67/20:ℝ)) (pu:=(281/80:ℝ)) (tl:=(0:ℝ)) (tu:=(1/8:ℝ))
    (A:=(12181547/10000000:ℝ)) (B:=(5274597/2500000:ℝ)) (CL:=(13672099/10000000:ℝ)) (CU:=(13881113/10000000:ℝ))
    (K:=(11921933/10000000:ℝ)) (L:=(0:ℝ)) (U:=(245183/2500000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(2:ℝ)) (X:=(12181547/10000000:ℝ))
        (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12181547 10000000 2 1 281 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (0:ℝ)+2=(2:ℝ) by norm_num, show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(0:ℝ)) (X:=(0:ℝ))
        (by norm_num) 281 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 0 1 0 1 80 281 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(1495183/1250000:ℝ)) (X:=(5274597/5000000:ℝ))
        (by norm_num) (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1495183 1250000 5274597 5000000 20 67 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(245183/2500000:ℝ)=(1495183/1250000:ℝ) by norm_num, show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    rw [show (5274597/2500000:ℝ)=2*(5274597/5000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(1/2:ℝ)) (X:=(245183/2500000:ℝ))
        (by norm_num) (by norm_num) 67 20 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1 2 245183 2500000 67 20 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(0:ℝ))/2=(1/2:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(13672099/10000000:ℝ))
        (by norm_num) 80 281 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13672099 10000000 3 1 281 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(281/80:ℝ)=(80/281:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(13881113/10000000:ℝ))
        (by norm_num) (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 13881113 10000000 20 67 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_59 {p t : ℝ}
    (ha : (523/160:ℝ)≤p) (hb : p≤(67/20:ℝ)) (hc : (15/32:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(523/160:ℝ)) (pu:=(67/20:ℝ)) (tl:=(15/32:ℝ)) (tu:=(1/2:ℝ))
    (A:=(1244177/1000000:ℝ)) (B:=(314987/156250:ℝ)) (CL:=(1388111/1000000:ℝ)) (CU:=(13994729/10000000:ℝ))
    (K:=(11677661/10000000:ℝ)) (L:=(395023/5000000:ℝ)) (U:=(26249/2000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(10395023/5000000:ℝ)) (X:=(1244177/1000000:ℝ))
        (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1244177 1000000 10395023 5000000 67 20 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (395023/5000000:ℝ)+2=(10395023/5000000:ℝ) by norm_num, show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(15/32:ℝ)) (X:=(395023/5000000:ℝ))
        (by norm_num) 67 20 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 395023 5000000 15 32 20 67 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(1026249/1000000:ℝ)) (X:=(314987/312500:ℝ))
        (by norm_num) (by norm_num) 160 523 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1026249 1000000 314987 312500 160 523 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(26249/2000000:ℝ)=(1026249/1000000:ℝ) by norm_num, show 1/(523/160:ℝ)=(160/523:ℝ) by norm_num]
    rw [show (314987/156250:ℝ)=2*(314987/312500:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(17/64:ℝ)) (X:=(26249/2000000:ℝ))
        (by norm_num) (by norm_num) 523 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 17 64 26249 2000000 523 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(15/32:ℝ))/2=(17/64:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(1388111/1000000:ℝ))
        (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1388111 1000000 3 1 67 20 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(13994729/10000000:ℝ))
        (by norm_num) (by norm_num) 160 523 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 13994729 10000000 160 523 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(523/160:ℝ)=(160/523:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_60 {p t : ℝ}
    (ha : (523/160:ℝ)≤p) (hb : p≤(67/20:ℝ)) (hc : (7/16:ℝ)≤t) (hd : t≤(15/32:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(523/160:ℝ)) (pu:=(67/20:ℝ)) (tl:=(7/16:ℝ)) (tu:=(15/32:ℝ))
    (A:=(2482513/2000000:ℝ)) (B:=(10095757/5000000:ℝ)) (CL:=(1388111/1000000:ℝ)) (CU:=(13994729/10000000:ℝ))
    (K:=(11677661/10000000:ℝ)) (L:=(627011/10000000:ℝ)) (U:=(158207/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20627011/10000000:ℝ)) (X:=(2482513/2000000:ℝ))
        (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2482513 2000000 20627011 10000000 67 20 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (627011/10000000:ℝ)+2=(20627011/10000000:ℝ) by norm_num, show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(7/16:ℝ)) (X:=(627011/10000000:ℝ))
        (by norm_num) 67 20 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 627011 10000000 7 16 20 67 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5158207/5000000:ℝ)) (X:=(10095757/10000000:ℝ))
        (by norm_num) (by norm_num) 160 523 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5158207 5000000 10095757 10000000 160 523 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(158207/10000000:ℝ)=(5158207/5000000:ℝ) by norm_num, show 1/(523/160:ℝ)=(160/523:ℝ) by norm_num]
    rw [show (10095757/5000000:ℝ)=2*(10095757/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(9/32:ℝ)) (X:=(158207/10000000:ℝ))
        (by norm_num) (by norm_num) 523 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 9 32 158207 10000000 523 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(7/16:ℝ))/2=(9/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(1388111/1000000:ℝ))
        (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1388111 1000000 3 1 67 20 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(13994729/10000000:ℝ))
        (by norm_num) (by norm_num) 160 523 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 13994729 10000000 160 523 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(523/160:ℝ)=(160/523:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_61 {p t : ℝ}
    (ha : (51/16:ℝ)≤p) (hb : p≤(523/160:ℝ)) (hc : (15/32:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(51/16:ℝ)) (pu:=(523/160:ℝ)) (tl:=(15/32:ℝ)) (tu:=(1/2:ℝ))
    (A:=(6259373/5000000:ℝ)) (B:=(10090811/5000000:ℝ)) (CL:=(6997363/5000000:ℝ)) (CU:=(14115139/10000000:ℝ))
    (K:=(357297/312500:ℝ)) (L:=(840211/10000000:ℝ)) (U:=(146171/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20840211/10000000:ℝ)) (X:=(6259373/5000000:ℝ))
        (by norm_num) 160 523 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6259373 5000000 20840211 10000000 523 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (840211/10000000:ℝ)+2=(20840211/10000000:ℝ) by norm_num, show 1/(523/160:ℝ)=(160/523:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(15/32:ℝ)) (X:=(840211/10000000:ℝ))
        (by norm_num) 523 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 840211 10000000 15 32 160 523 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5146171/5000000:ℝ)) (X:=(10090811/10000000:ℝ))
        (by norm_num) (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5146171 5000000 10090811 10000000 16 51 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(146171/10000000:ℝ)=(5146171/5000000:ℝ) by norm_num, show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    rw [show (10090811/5000000:ℝ)=2*(10090811/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(17/64:ℝ)) (X:=(146171/10000000:ℝ))
        (by norm_num) (by norm_num) 51 16 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 17 64 146171 10000000 51 16 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(15/32:ℝ))/2=(17/64:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(6997363/5000000:ℝ))
        (by norm_num) 160 523 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6997363 5000000 3 1 523 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(523/160:ℝ)=(160/523:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(14115139/10000000:ℝ))
        (by norm_num) (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 14115139 10000000 16 51 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_62 {p t : ℝ}
    (ha : (51/16:ℝ)≤p) (hb : p≤(523/160:ℝ)) (hc : (7/16:ℝ)≤t) (hd : t≤(15/32:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(51/16:ℝ)) (pu:=(523/160:ℝ)) (tl:=(7/16:ℝ)) (tu:=(15/32:ℝ))
    (A:=(12487483/10000000:ℝ)) (B:=(5054373/2500000:ℝ)) (CL:=(6997363/5000000:ℝ)) (CU:=(14115139/10000000:ℝ))
    (K:=(357297/312500:ℝ)) (L:=(670573/10000000:ℝ)) (U:=(87691/5000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20670573/10000000:ℝ)) (X:=(12487483/10000000:ℝ))
        (by norm_num) 160 523 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12487483 10000000 20670573 10000000 523 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (670573/10000000:ℝ)+2=(20670573/10000000:ℝ) by norm_num, show 1/(523/160:ℝ)=(160/523:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(7/16:ℝ)) (X:=(670573/10000000:ℝ))
        (by norm_num) 523 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 670573 10000000 7 16 160 523 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(2587691/2500000:ℝ)) (X:=(5054373/5000000:ℝ))
        (by norm_num) (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2587691 2500000 5054373 5000000 16 51 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(87691/5000000:ℝ)=(2587691/2500000:ℝ) by norm_num, show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    rw [show (5054373/2500000:ℝ)=2*(5054373/5000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(9/32:ℝ)) (X:=(87691/5000000:ℝ))
        (by norm_num) (by norm_num) 51 16 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 9 32 87691 5000000 51 16 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(7/16:ℝ))/2=(9/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(6997363/5000000:ℝ))
        (by norm_num) 160 523 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6997363 5000000 3 1 523 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(523/160:ℝ)=(160/523:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(14115139/10000000:ℝ))
        (by norm_num) (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 14115139 10000000 16 51 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_63 {p t : ℝ}
    (ha : (523/160:ℝ)≤p) (hb : p≤(67/20:ℝ)) (hc : (3/8:ℝ)≤t) (hd : t≤(7/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(523/160:ℝ)) (pu:=(67/20:ℝ)) (tl:=(3/8:ℝ)) (tu:=(7/16:ℝ))
    (A:=(618347/500000:ℝ)) (B:=(5067267/2500000:ℝ)) (CL:=(1388111/1000000:ℝ)) (CU:=(13994729/10000000:ℝ))
    (K:=(11677661/10000000:ℝ)) (L:=(374113/10000000:ℝ)) (U:=(223251/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20374113/10000000:ℝ)) (X:=(618347/500000:ℝ))
        (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 618347 500000 20374113 10000000 67 20 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (374113/10000000:ℝ)+2=(20374113/10000000:ℝ) by norm_num, show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3/8:ℝ)) (X:=(374113/10000000:ℝ))
        (by norm_num) 67 20 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 374113 10000000 3 8 20 67 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5223251/5000000:ℝ)) (X:=(5067267/5000000:ℝ))
        (by norm_num) (by norm_num) 160 523 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5223251 5000000 5067267 5000000 160 523 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(223251/10000000:ℝ)=(5223251/5000000:ℝ) by norm_num, show 1/(523/160:ℝ)=(160/523:ℝ) by norm_num]
    rw [show (5067267/2500000:ℝ)=2*(5067267/5000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(5/16:ℝ)) (X:=(223251/10000000:ℝ))
        (by norm_num) (by norm_num) 523 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5 16 223251 10000000 523 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(3/8:ℝ))/2=(5/16:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(1388111/1000000:ℝ))
        (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1388111 1000000 3 1 67 20 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(13994729/10000000:ℝ))
        (by norm_num) (by norm_num) 160 523 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 13994729 10000000 160 523 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(523/160:ℝ)=(160/523:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_64 {p t : ℝ}
    (ha : (51/16:ℝ)≤p) (hb : p≤(523/160:ℝ)) (hc : (3/8:ℝ)≤t) (hd : t≤(7/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(51/16:ℝ)) (pu:=(523/160:ℝ)) (tl:=(3/8:ℝ)) (tu:=(7/16:ℝ))
    (A:=(194347/156250:ℝ)) (B:=(10151441/5000000:ℝ)) (CL:=(6997363/5000000:ℝ)) (CU:=(14115139/10000000:ℝ))
    (K:=(357297/312500:ℝ)) (L:=(405147/10000000:ℝ)) (U:=(245379/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20405147/10000000:ℝ)) (X:=(194347/156250:ℝ))
        (by norm_num) 160 523 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 194347 156250 20405147 10000000 523 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (405147/10000000:ℝ)+2=(20405147/10000000:ℝ) by norm_num, show 1/(523/160:ℝ)=(160/523:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3/8:ℝ)) (X:=(405147/10000000:ℝ))
        (by norm_num) 523 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 405147 10000000 3 8 160 523 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5245379/5000000:ℝ)) (X:=(10151441/10000000:ℝ))
        (by norm_num) (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5245379 5000000 10151441 10000000 16 51 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(245379/10000000:ℝ)=(5245379/5000000:ℝ) by norm_num, show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    rw [show (10151441/5000000:ℝ)=2*(10151441/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(5/16:ℝ)) (X:=(245379/10000000:ℝ))
        (by norm_num) (by norm_num) 51 16 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5 16 245379 10000000 51 16 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(3/8:ℝ))/2=(5/16:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(6997363/5000000:ℝ))
        (by norm_num) 160 523 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6997363 5000000 3 1 523 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(523/160:ℝ)=(160/523:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(14115139/10000000:ℝ))
        (by norm_num) (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 14115139 10000000 16 51 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_65 {p t : ℝ}
    (ha : (497/160:ℝ)≤p) (hb : p≤(51/16:ℝ)) (hc : (15/32:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(497/160:ℝ)) (pu:=(51/16:ℝ)) (tl:=(15/32:ℝ)) (tu:=(1/2:ℝ))
    (A:=(12600739/10000000:ℝ)) (B:=(5051841/2500000:ℝ)) (CL:=(220549/156250:ℝ)) (CU:=(7121483/5000000:ℝ))
    (K:=(11189471/10000000:ℝ)) (L:=(446781/5000000:ℝ)) (U:=(81397/5000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(10446781/5000000:ℝ)) (X:=(12600739/10000000:ℝ))
        (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12600739 10000000 10446781 5000000 51 16 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (446781/5000000:ℝ)+2=(10446781/5000000:ℝ) by norm_num, show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(15/32:ℝ)) (X:=(446781/5000000:ℝ))
        (by norm_num) 51 16 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 446781 5000000 15 32 16 51 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(2581397/2500000:ℝ)) (X:=(5051841/5000000:ℝ))
        (by norm_num) (by norm_num) 160 497 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2581397 2500000 5051841 5000000 160 497 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(81397/5000000:ℝ)=(2581397/2500000:ℝ) by norm_num, show 1/(497/160:ℝ)=(160/497:ℝ) by norm_num]
    rw [show (5051841/2500000:ℝ)=2*(5051841/5000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(17/64:ℝ)) (X:=(81397/5000000:ℝ))
        (by norm_num) (by norm_num) 497 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 17 64 81397 5000000 497 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(15/32:ℝ))/2=(17/64:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(220549/156250:ℝ))
        (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 220549 156250 3 1 51 16 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7121483/5000000:ℝ))
        (by norm_num) (by norm_num) 160 497 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7121483 5000000 160 497 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(497/160:ℝ)=(160/497:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_66 {p t : ℝ}
    (ha : (497/160:ℝ)≤p) (hb : p≤(51/16:ℝ)) (hc : (7/16:ℝ)≤t) (hd : t≤(15/32:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(497/160:ℝ)) (pu:=(51/16:ℝ)) (tl:=(7/16:ℝ)) (tu:=(15/32:ℝ))
    (A:=(6283633/5000000:ℝ)) (B:=(632723/312500:ℝ)) (CL:=(220549/156250:ℝ)) (CU:=(7121483/5000000:ℝ))
    (K:=(11189471/10000000:ℝ)) (L:=(717161/10000000:ℝ)) (U:=(194423/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20717161/10000000:ℝ)) (X:=(6283633/5000000:ℝ))
        (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6283633 5000000 20717161 10000000 51 16 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (717161/10000000:ℝ)+2=(20717161/10000000:ℝ) by norm_num, show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(7/16:ℝ)) (X:=(717161/10000000:ℝ))
        (by norm_num) 51 16 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 717161 10000000 7 16 16 51 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5194423/5000000:ℝ)) (X:=(632723/625000:ℝ))
        (by norm_num) (by norm_num) 160 497 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5194423 5000000 632723 625000 160 497 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(194423/10000000:ℝ)=(5194423/5000000:ℝ) by norm_num, show 1/(497/160:ℝ)=(160/497:ℝ) by norm_num]
    rw [show (632723/312500:ℝ)=2*(632723/625000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(9/32:ℝ)) (X:=(194423/10000000:ℝ))
        (by norm_num) (by norm_num) 497 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 9 32 194423 10000000 497 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(7/16:ℝ))/2=(9/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(220549/156250:ℝ))
        (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 220549 156250 3 1 51 16 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7121483/5000000:ℝ))
        (by norm_num) (by norm_num) 160 497 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7121483 5000000 160 497 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(497/160:ℝ)=(160/497:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_67 {p t : ℝ}
    (ha : (121/40:ℝ)≤p) (hb : p≤(497/160:ℝ)) (hc : (15/32:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(121/40:ℝ)) (pu:=(497/160:ℝ)) (tl:=(15/32:ℝ)) (tu:=(1/2:ℝ))
    (A:=(3172059/2500000:ℝ)) (B:=(632403/312500:ℝ)) (CL:=(14242963/10000000:ℝ)) (CU:=(7189457/5000000:ℝ))
    (K:=(10945569/10000000:ℝ)) (L:=(9503/100000:ℝ)) (U:=(45327/2500000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(209503/100000:ℝ)) (X:=(3172059/2500000:ℝ))
        (by norm_num) 160 497 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3172059 2500000 209503 100000 497 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (9503/100000:ℝ)+2=(209503/100000:ℝ) by norm_num, show 1/(497/160:ℝ)=(160/497:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(15/32:ℝ)) (X:=(9503/100000:ℝ))
        (by norm_num) 497 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 9503 100000 15 32 160 497 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(1295327/1250000:ℝ)) (X:=(632403/625000:ℝ))
        (by norm_num) (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1295327 1250000 632403 625000 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(45327/2500000:ℝ)=(1295327/1250000:ℝ) by norm_num, show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    rw [show (632403/312500:ℝ)=2*(632403/625000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(17/64:ℝ)) (X:=(45327/2500000:ℝ))
        (by norm_num) (by norm_num) 121 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 17 64 45327 2500000 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(15/32:ℝ))/2=(17/64:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(14242963/10000000:ℝ))
        (by norm_num) 160 497 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14242963 10000000 3 1 497 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(497/160:ℝ)=(160/497:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7189457/5000000:ℝ))
        (by norm_num) (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7189457 5000000 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_68 {p t : ℝ}
    (ha : (121/40:ℝ)≤p) (hb : p≤(497/160:ℝ)) (hc : (7/16:ℝ)≤t) (hd : t≤(15/32:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(121/40:ℝ)) (pu:=(497/160:ℝ)) (tl:=(7/16:ℝ)) (tu:=(15/32:ℝ))
    (A:=(3163097/2500000:ℝ)) (B:=(10140493/5000000:ℝ)) (CL:=(14242963/10000000:ℝ)) (CU:=(7189457/5000000:ℝ))
    (K:=(10945569/10000000:ℝ)) (L:=(383493/5000000:ℝ)) (U:=(21553/1000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(10383493/5000000:ℝ)) (X:=(3163097/2500000:ℝ))
        (by norm_num) 160 497 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3163097 2500000 10383493 5000000 497 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (383493/5000000:ℝ)+2=(10383493/5000000:ℝ) by norm_num, show 1/(497/160:ℝ)=(160/497:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(7/16:ℝ)) (X:=(383493/5000000:ℝ))
        (by norm_num) 497 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 383493 5000000 7 16 160 497 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(521553/500000:ℝ)) (X:=(10140493/10000000:ℝ))
        (by norm_num) (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 521553 500000 10140493 10000000 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(21553/1000000:ℝ)=(521553/500000:ℝ) by norm_num, show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    rw [show (10140493/5000000:ℝ)=2*(10140493/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(9/32:ℝ)) (X:=(21553/1000000:ℝ))
        (by norm_num) (by norm_num) 121 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 9 32 21553 1000000 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(7/16:ℝ))/2=(9/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(14242963/10000000:ℝ))
        (by norm_num) 160 497 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14242963 10000000 3 1 497 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(497/160:ℝ)=(160/497:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7189457/5000000:ℝ))
        (by norm_num) (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7189457 5000000 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_69 {p t : ℝ}
    (ha : (497/160:ℝ)≤p) (hb : p≤(51/16:ℝ)) (hc : (3/8:ℝ)≤t) (hd : t≤(7/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(497/160:ℝ)) (pu:=(51/16:ℝ)) (tl:=(3/8:ℝ)) (tu:=(7/16:ℝ))
    (A:=(12514037/10000000:ℝ)) (B:=(1271321/625000:ℝ)) (CL:=(220549/156250:ℝ)) (CU:=(7121483/5000000:ℝ))
    (K:=(11189471/10000000:ℝ)) (L:=(109689/2500000:ℝ)) (U:=(2697/100000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(5109689/2500000:ℝ)) (X:=(12514037/10000000:ℝ))
        (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12514037 10000000 5109689 2500000 51 16 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (109689/2500000:ℝ)+2=(5109689/2500000:ℝ) by norm_num, show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3/8:ℝ)) (X:=(109689/2500000:ℝ))
        (by norm_num) 51 16 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 109689 2500000 3 8 16 51 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(52697/50000:ℝ)) (X:=(1271321/1250000:ℝ))
        (by norm_num) (by norm_num) 160 497 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 52697 50000 1271321 1250000 160 497 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(2697/100000:ℝ)=(52697/50000:ℝ) by norm_num, show 1/(497/160:ℝ)=(160/497:ℝ) by norm_num]
    rw [show (1271321/625000:ℝ)=2*(1271321/1250000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(5/16:ℝ)) (X:=(2697/100000:ℝ))
        (by norm_num) (by norm_num) 497 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5 16 2697 100000 497 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(3/8:ℝ))/2=(5/16:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(220549/156250:ℝ))
        (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 220549 156250 3 1 51 16 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7121483/5000000:ℝ))
        (by norm_num) (by norm_num) 160 497 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7121483 5000000 160 497 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(497/160:ℝ)=(160/497:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_70 {p t : ℝ}
    (ha : (121/40:ℝ)≤p) (hb : p≤(497/160:ℝ)) (hc : (3/8:ℝ)≤t) (hd : t≤(7/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(121/40:ℝ)) (pu:=(497/160:ℝ)) (tl:=(3/8:ℝ)) (tu:=(7/16:ℝ))
    (A:=(12594873/10000000:ℝ)) (B:=(10192223/5000000:ℝ)) (CL:=(14242963/10000000:ℝ)) (CU:=(7189457/5000000:ℝ))
    (K:=(10945569/10000000:ℝ)) (L:=(475153/10000000:ℝ)) (U:=(296431/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20475153/10000000:ℝ)) (X:=(12594873/10000000:ℝ))
        (by norm_num) 160 497 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12594873 10000000 20475153 10000000 497 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (475153/10000000:ℝ)+2=(20475153/10000000:ℝ) by norm_num, show 1/(497/160:ℝ)=(160/497:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3/8:ℝ)) (X:=(475153/10000000:ℝ))
        (by norm_num) 497 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 475153 10000000 3 8 160 497 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5296431/5000000:ℝ)) (X:=(10192223/10000000:ℝ))
        (by norm_num) (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5296431 5000000 10192223 10000000 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(296431/10000000:ℝ)=(5296431/5000000:ℝ) by norm_num, show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    rw [show (10192223/5000000:ℝ)=2*(10192223/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(5/16:ℝ)) (X:=(296431/10000000:ℝ))
        (by norm_num) (by norm_num) 121 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5 16 296431 10000000 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(3/8:ℝ))/2=(5/16:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(14242963/10000000:ℝ))
        (by norm_num) 160 497 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14242963 10000000 3 1 497 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(497/160:ℝ)=(160/497:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7189457/5000000:ℝ))
        (by norm_num) (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7189457 5000000 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_71 {p t : ℝ}
    (ha : (51/16:ℝ)≤p) (hb : p≤(67/20:ℝ)) (hc : (5/16:ℝ)≤t) (hd : t≤(3/8:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(51/16:ℝ)) (pu:=(67/20:ℝ)) (tl:=(5/16:ℝ)) (tu:=(3/8:ℝ))
    (A:=(2467173/2000000:ℝ)) (B:=(159438/78125:ℝ)) (CL:=(1388111/1000000:ℝ)) (CU:=(14115139/10000000:ℝ))
    (K:=(357297/312500:ℝ)) (L:=(50779/2500000:ℝ)) (U:=(41561/1250000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(5050779/2500000:ℝ)) (X:=(2467173/2000000:ℝ))
        (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2467173 2000000 5050779 2500000 67 20 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (50779/2500000:ℝ)+2=(5050779/2500000:ℝ) by norm_num, show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(5/16:ℝ)) (X:=(50779/2500000:ℝ))
        (by norm_num) 67 20 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 50779 2500000 5 16 20 67 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(666561/625000:ℝ)) (X:=(79719/78125:ℝ))
        (by norm_num) (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 666561 625000 79719 78125 16 51 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(41561/1250000:ℝ)=(666561/625000:ℝ) by norm_num, show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    rw [show (159438/78125:ℝ)=2*(79719/78125:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(11/32:ℝ)) (X:=(41561/1250000:ℝ))
        (by norm_num) (by norm_num) 51 16 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 11 32 41561 1250000 51 16 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(5/16:ℝ))/2=(11/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(1388111/1000000:ℝ))
        (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1388111 1000000 3 1 67 20 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(14115139/10000000:ℝ))
        (by norm_num) (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 14115139 10000000 16 51 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_72 {p t : ℝ}
    (ha : (51/16:ℝ)≤p) (hb : p≤(67/20:ℝ)) (hc : (1/4:ℝ)≤t) (hd : t≤(5/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(51/16:ℝ)) (pu:=(67/20:ℝ)) (tl:=(1/4:ℝ)) (tu:=(5/16:ℝ))
    (A:=(6158169/5000000:ℝ)) (B:=(5133699/2500000:ℝ)) (CL:=(1388111/1000000:ℝ)) (CU:=(14115139/10000000:ℝ))
    (K:=(357297/312500:ℝ)) (L:=(48091/5000000:ℝ)) (U:=(438759/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(10048091/5000000:ℝ)) (X:=(6158169/5000000:ℝ))
        (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6158169 5000000 10048091 5000000 67 20 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (48091/5000000:ℝ)+2=(10048091/5000000:ℝ) by norm_num, show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(1/4:ℝ)) (X:=(48091/5000000:ℝ))
        (by norm_num) 67 20 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 48091 5000000 1 4 20 67 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5438759/5000000:ℝ)) (X:=(5133699/5000000:ℝ))
        (by norm_num) (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5438759 5000000 5133699 5000000 16 51 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(438759/10000000:ℝ)=(5438759/5000000:ℝ) by norm_num, show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    rw [show (5133699/2500000:ℝ)=2*(5133699/5000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3/8:ℝ)) (X:=(438759/10000000:ℝ))
        (by norm_num) (by norm_num) 51 16 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 8 438759 10000000 51 16 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(1/4:ℝ))/2=(3/8:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(1388111/1000000:ℝ))
        (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1388111 1000000 3 1 67 20 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(14115139/10000000:ℝ))
        (by norm_num) (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 14115139 10000000 16 51 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_73 {p t : ℝ}
    (ha : (121/40:ℝ)≤p) (hb : p≤(51/16:ℝ)) (hc : (5/16:ℝ)≤t) (hd : t≤(3/8:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(121/40:ℝ)) (pu:=(51/16:ℝ)) (tl:=(5/16:ℝ)) (tu:=(3/8:ℝ))
    (A:=(1247677/1000000:ℝ)) (B:=(10254849/5000000:ℝ)) (CL:=(220549/156250:ℝ)) (CU:=(7189457/5000000:ℝ))
    (K:=(10945569/10000000:ℝ)) (L:=(1917/78125:ℝ)) (U:=(39549/1000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(158167/78125:ℝ)) (X:=(1247677/1000000:ℝ))
        (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1247677 1000000 158167 78125 51 16 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1917/78125:ℝ)+2=(158167/78125:ℝ) by norm_num, show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(5/16:ℝ)) (X:=(1917/78125:ℝ))
        (by norm_num) 51 16 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1917 78125 5 16 16 51 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(539549/500000:ℝ)) (X:=(10254849/10000000:ℝ))
        (by norm_num) (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 539549 500000 10254849 10000000 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(39549/1000000:ℝ)=(539549/500000:ℝ) by norm_num, show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    rw [show (10254849/5000000:ℝ)=2*(10254849/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(11/32:ℝ)) (X:=(39549/1000000:ℝ))
        (by norm_num) (by norm_num) 121 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 11 32 39549 1000000 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(5/16:ℝ))/2=(11/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(220549/156250:ℝ))
        (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 220549 156250 3 1 51 16 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7189457/5000000:ℝ))
        (by norm_num) (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7189457 5000000 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_74 {p t : ℝ}
    (ha : (121/40:ℝ)≤p) (hb : p≤(51/16:ℝ)) (hc : (1/4:ℝ)≤t) (hd : t≤(5/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(121/40:ℝ)) (pu:=(51/16:ℝ)) (tl:=(1/4:ℝ)) (tu:=(5/16:ℝ))
    (A:=(3113143/2500000:ℝ)) (B:=(2582281/1250000:ℝ)) (CL:=(220549/156250:ℝ)) (CU:=(7189457/5000000:ℝ))
    (K:=(10945569/10000000:ℝ)) (L:=(30121/2500000:ℝ)) (U:=(128643/2500000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(5030121/2500000:ℝ)) (X:=(3113143/2500000:ℝ))
        (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3113143 2500000 5030121 2500000 51 16 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (30121/2500000:ℝ)+2=(5030121/2500000:ℝ) by norm_num, show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(1/4:ℝ)) (X:=(30121/2500000:ℝ))
        (by norm_num) 51 16 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 30121 2500000 1 4 16 51 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(1378643/1250000:ℝ)) (X:=(2582281/2500000:ℝ))
        (by norm_num) (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1378643 1250000 2582281 2500000 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(128643/2500000:ℝ)=(1378643/1250000:ℝ) by norm_num, show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    rw [show (2582281/1250000:ℝ)=2*(2582281/2500000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3/8:ℝ)) (X:=(128643/2500000:ℝ))
        (by norm_num) (by norm_num) 121 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 8 128643 2500000 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(1/4:ℝ))/2=(3/8:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(220549/156250:ℝ))
        (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 220549 156250 3 1 51 16 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7189457/5000000:ℝ))
        (by norm_num) (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7189457 5000000 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_75 {p t : ℝ}
    (ha : (471/160:ℝ)≤p) (hb : p≤(121/40:ℝ)) (hc : (15/32:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(471/160:ℝ)) (pu:=(121/40:ℝ)) (tl:=(15/32:ℝ)) (tu:=(1/2:ℝ))
    (A:=(12781783/10000000:ℝ)) (B:=(5067701/2500000:ℝ)) (CL:=(14378911/10000000:ℝ)) (CU:=(14523773/10000000:ℝ))
    (K:=(2675453/2500000:ℝ)) (L:=(1010641/10000000:ℝ)) (U:=(201927/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(21010641/10000000:ℝ)) (X:=(12781783/10000000:ℝ))
        (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12781783 10000000 21010641 10000000 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1010641/10000000:ℝ)+2=(21010641/10000000:ℝ) by norm_num, show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(15/32:ℝ)) (X:=(1010641/10000000:ℝ))
        (by norm_num) 121 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1010641 10000000 15 32 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5201927/5000000:ℝ)) (X:=(5067701/5000000:ℝ))
        (by norm_num) (by norm_num) 160 471 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5201927 5000000 5067701 5000000 160 471 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(201927/10000000:ℝ)=(5201927/5000000:ℝ) by norm_num, show 1/(471/160:ℝ)=(160/471:ℝ) by norm_num]
    rw [show (5067701/2500000:ℝ)=2*(5067701/5000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(17/64:ℝ)) (X:=(201927/10000000:ℝ))
        (by norm_num) (by norm_num) 471 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 17 64 201927 10000000 471 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(15/32:ℝ))/2=(17/64:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(14378911/10000000:ℝ))
        (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14378911 10000000 3 1 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(14523773/10000000:ℝ))
        (by norm_num) (by norm_num) 160 471 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 14523773 10000000 160 471 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(471/160:ℝ)=(160/471:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_76 {p t : ℝ}
    (ha : (471/160:ℝ)≤p) (hb : p≤(121/40:ℝ)) (hc : (7/16:ℝ)≤t) (hd : t≤(15/32:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(471/160:ℝ)) (pu:=(121/40:ℝ)) (tl:=(7/16:ℝ)) (tu:=(15/32:ℝ))
    (A:=(6371691/5000000:ℝ)) (B:=(2539959/1250000:ℝ)) (CL:=(14378911/10000000:ℝ)) (CU:=(14523773/10000000:ℝ))
    (K:=(2675453/2500000:ℝ)) (L:=(51267/625000:ℝ)) (U:=(238929/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(1301267/625000:ℝ)) (X:=(6371691/5000000:ℝ))
        (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6371691 5000000 1301267 625000 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (51267/625000:ℝ)+2=(1301267/625000:ℝ) by norm_num, show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(7/16:ℝ)) (X:=(51267/625000:ℝ))
        (by norm_num) 121 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 51267 625000 7 16 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5238929/5000000:ℝ)) (X:=(2539959/2500000:ℝ))
        (by norm_num) (by norm_num) 160 471 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5238929 5000000 2539959 2500000 160 471 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(238929/10000000:ℝ)=(5238929/5000000:ℝ) by norm_num, show 1/(471/160:ℝ)=(160/471:ℝ) by norm_num]
    rw [show (2539959/1250000:ℝ)=2*(2539959/2500000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(9/32:ℝ)) (X:=(238929/10000000:ℝ))
        (by norm_num) (by norm_num) 471 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 9 32 238929 10000000 471 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(7/16:ℝ))/2=(9/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(14378911/10000000:ℝ))
        (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14378911 10000000 3 1 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(14523773/10000000:ℝ))
        (by norm_num) (by norm_num) 160 471 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 14523773 10000000 160 471 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(471/160:ℝ)=(160/471:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_77 {p t : ℝ}
    (ha : (229/80:ℝ)≤p) (hb : p≤(471/160:ℝ)) (hc : (15/32:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(229/80:ℝ)) (pu:=(471/160:ℝ)) (tl:=(15/32:ℝ)) (tu:=(1/2:ℝ))
    (A:=(12882003/10000000:ℝ)) (B:=(10154887/5000000:ℝ)) (CL:=(1452377/1000000:ℝ)) (CU:=(7339221/5000000:ℝ))
    (K:=(10458211/10000000:ℝ)) (L:=(1074813/10000000:ℝ)) (U:=(224891/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(21074813/10000000:ℝ)) (X:=(12882003/10000000:ℝ))
        (by norm_num) 160 471 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12882003 10000000 21074813 10000000 471 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1074813/10000000:ℝ)+2=(21074813/10000000:ℝ) by norm_num, show 1/(471/160:ℝ)=(160/471:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(15/32:ℝ)) (X:=(1074813/10000000:ℝ))
        (by norm_num) 471 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1074813 10000000 15 32 160 471 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5224891/5000000:ℝ)) (X:=(10154887/10000000:ℝ))
        (by norm_num) (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5224891 5000000 10154887 10000000 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(224891/10000000:ℝ)=(5224891/5000000:ℝ) by norm_num, show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    rw [show (10154887/5000000:ℝ)=2*(10154887/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(17/64:ℝ)) (X:=(224891/10000000:ℝ))
        (by norm_num) (by norm_num) 229 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 17 64 224891 10000000 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(15/32:ℝ))/2=(17/64:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(1452377/1000000:ℝ))
        (by norm_num) 160 471 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1452377 1000000 3 1 471 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(471/160:ℝ)=(160/471:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7339221/5000000:ℝ))
        (by norm_num) (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7339221 5000000 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_78 {p t : ℝ}
    (ha : (229/80:ℝ)≤p) (hb : p≤(471/160:ℝ)) (hc : (7/16:ℝ)≤t) (hd : t≤(15/32:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(229/80:ℝ)) (pu:=(471/160:ℝ)) (tl:=(7/16:ℝ)) (tu:=(15/32:ℝ))
    (A:=(6420427/5000000:ℝ)) (B:=(10181963/5000000:ℝ)) (CL:=(1452377/1000000:ℝ)) (CU:=(7339221/5000000:ℝ))
    (K:=(10458211/10000000:ℝ)) (L:=(43863/500000:ℝ)) (U:=(66217/2500000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(1043863/500000:ℝ)) (X:=(6420427/5000000:ℝ))
        (by norm_num) 160 471 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6420427 5000000 1043863 500000 471 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (43863/500000:ℝ)+2=(1043863/500000:ℝ) by norm_num, show 1/(471/160:ℝ)=(160/471:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(7/16:ℝ)) (X:=(43863/500000:ℝ))
        (by norm_num) 471 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 43863 500000 7 16 160 471 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(1316217/1250000:ℝ)) (X:=(10181963/10000000:ℝ))
        (by norm_num) (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1316217 1250000 10181963 10000000 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(66217/2500000:ℝ)=(1316217/1250000:ℝ) by norm_num, show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    rw [show (10181963/5000000:ℝ)=2*(10181963/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(9/32:ℝ)) (X:=(66217/2500000:ℝ))
        (by norm_num) (by norm_num) 229 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 9 32 66217 2500000 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(7/16:ℝ))/2=(9/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(1452377/1000000:ℝ))
        (by norm_num) 160 471 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1452377 1000000 3 1 471 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(471/160:ℝ)=(160/471:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7339221/5000000:ℝ))
        (by norm_num) (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7339221 5000000 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_79 {p t : ℝ}
    (ha : (471/160:ℝ)≤p) (hb : p≤(121/40:ℝ)) (hc : (3/8:ℝ)≤t) (hd : t≤(7/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(471/160:ℝ)) (pu:=(121/40:ℝ)) (tl:=(3/8:ℝ)) (tu:=(7/16:ℝ))
    (A:=(12681221/10000000:ℝ)) (B:=(5108381/2500000:ℝ)) (CL:=(14378911/10000000:ℝ)) (CU:=(14523773/10000000:ℝ))
    (K:=(2675453/2500000:ℝ)) (L:=(514569/10000000:ℝ)) (U:=(81453/2500000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20514569/10000000:ℝ)) (X:=(12681221/10000000:ℝ))
        (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12681221 10000000 20514569 10000000 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (514569/10000000:ℝ)+2=(20514569/10000000:ℝ) by norm_num, show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3/8:ℝ)) (X:=(514569/10000000:ℝ))
        (by norm_num) 121 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 514569 10000000 3 8 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(1331453/1250000:ℝ)) (X:=(5108381/5000000:ℝ))
        (by norm_num) (by norm_num) 160 471 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1331453 1250000 5108381 5000000 160 471 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(81453/2500000:ℝ)=(1331453/1250000:ℝ) by norm_num, show 1/(471/160:ℝ)=(160/471:ℝ) by norm_num]
    rw [show (5108381/2500000:ℝ)=2*(5108381/5000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(5/16:ℝ)) (X:=(81453/2500000:ℝ))
        (by norm_num) (by norm_num) 471 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5 16 81453 2500000 471 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(3/8:ℝ))/2=(5/16:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(14378911/10000000:ℝ))
        (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14378911 10000000 3 1 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(14523773/10000000:ℝ))
        (by norm_num) (by norm_num) 160 471 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 14523773 10000000 160 471 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(471/160:ℝ)=(160/471:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_80 {p t : ℝ}
    (ha : (229/80:ℝ)≤p) (hb : p≤(471/160:ℝ)) (hc : (3/8:ℝ)≤t) (hd : t≤(7/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(229/80:ℝ)) (pu:=(471/160:ℝ)) (tl:=(3/8:ℝ)) (tu:=(7/16:ℝ))
    (A:=(12773651/10000000:ℝ)) (B:=(2048919/1000000:ℝ)) (CL:=(1452377/1000000:ℝ)) (CU:=(7339221/5000000:ℝ))
    (K:=(10458211/10000000:ℝ)) (L:=(278627/5000000:ℝ)) (U:=(71621/2000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(10278627/5000000:ℝ)) (X:=(12773651/10000000:ℝ))
        (by norm_num) 160 471 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12773651 10000000 10278627 5000000 471 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (278627/5000000:ℝ)+2=(10278627/5000000:ℝ) by norm_num, show 1/(471/160:ℝ)=(160/471:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3/8:ℝ)) (X:=(278627/5000000:ℝ))
        (by norm_num) 471 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 278627 5000000 3 8 160 471 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(1071621/1000000:ℝ)) (X:=(2048919/2000000:ℝ))
        (by norm_num) (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1071621 1000000 2048919 2000000 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(71621/2000000:ℝ)=(1071621/1000000:ℝ) by norm_num, show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    rw [show (2048919/1000000:ℝ)=2*(2048919/2000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(5/16:ℝ)) (X:=(71621/2000000:ℝ))
        (by norm_num) (by norm_num) 229 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5 16 71621 2000000 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(3/8:ℝ))/2=(5/16:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(1452377/1000000:ℝ))
        (by norm_num) 160 471 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1452377 1000000 3 1 471 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(471/160:ℝ)=(160/471:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7339221/5000000:ℝ))
        (by norm_num) (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7339221 5000000 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_81 {p t : ℝ}
    (ha : (89/32:ℝ)≤p) (hb : p≤(229/80:ℝ)) (hc : (15/32:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(89/32:ℝ)) (pu:=(229/80:ℝ)) (tl:=(15/32:ℝ)) (tu:=(1/2:ℝ))
    (A:=(6494799/5000000:ℝ)) (B:=(101773/50000:ℝ)) (CL:=(14678439/10000000:ℝ)) (CU:=(7421971/5000000:ℝ))
    (K:=(10214779/10000000:ℝ)) (L:=(57153/500000:ℝ)) (U:=(250467/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(1057153/500000:ℝ)) (X:=(6494799/5000000:ℝ))
        (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6494799 5000000 1057153 500000 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (57153/500000:ℝ)+2=(1057153/500000:ℝ) by norm_num, show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(15/32:ℝ)) (X:=(57153/500000:ℝ))
        (by norm_num) 229 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 57153 500000 15 32 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5250467/5000000:ℝ)) (X:=(101773/100000:ℝ))
        (by norm_num) (by norm_num) 32 89 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5250467 5000000 101773 100000 32 89 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(250467/10000000:ℝ)=(5250467/5000000:ℝ) by norm_num, show 1/(89/32:ℝ)=(32/89:ℝ) by norm_num]
    rw [show (101773/50000:ℝ)=2*(101773/100000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(17/64:ℝ)) (X:=(250467/10000000:ℝ))
        (by norm_num) (by norm_num) 89 32 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 17 64 250467 10000000 89 32 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(15/32:ℝ))/2=(17/64:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(14678439/10000000:ℝ))
        (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14678439 10000000 3 1 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7421971/5000000:ℝ))
        (by norm_num) (by norm_num) 32 89 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7421971 5000000 32 89 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(89/32:ℝ)=(32/89:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_82 {p t : ℝ}
    (ha : (89/32:ℝ)≤p) (hb : p≤(229/80:ℝ)) (hc : (7/16:ℝ)≤t) (hd : t≤(15/32:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(89/32:ℝ)) (pu:=(229/80:ℝ)) (tl:=(7/16:ℝ)) (tu:=(15/32:ℝ))
    (A:=(3236373/2500000:ℝ)) (B:=(10207299/5000000:ℝ)) (CL:=(14678439/10000000:ℝ)) (CU:=(7421971/5000000:ℝ))
    (K:=(10214779/10000000:ℝ)) (L:=(29319/312500:ℝ)) (U:=(36703/1250000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(654319/312500:ℝ)) (X:=(3236373/2500000:ℝ))
        (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3236373 2500000 654319 312500 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (29319/312500:ℝ)+2=(654319/312500:ℝ) by norm_num, show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(7/16:ℝ)) (X:=(29319/312500:ℝ))
        (by norm_num) 229 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 29319 312500 7 16 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(661703/625000:ℝ)) (X:=(10207299/10000000:ℝ))
        (by norm_num) (by norm_num) 32 89 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 661703 625000 10207299 10000000 32 89 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(36703/1250000:ℝ)=(661703/625000:ℝ) by norm_num, show 1/(89/32:ℝ)=(32/89:ℝ) by norm_num]
    rw [show (10207299/5000000:ℝ)=2*(10207299/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(9/32:ℝ)) (X:=(36703/1250000:ℝ))
        (by norm_num) (by norm_num) 89 32 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 9 32 36703 1250000 89 32 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(7/16:ℝ))/2=(9/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(14678439/10000000:ℝ))
        (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14678439 10000000 3 1 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7421971/5000000:ℝ))
        (by norm_num) (by norm_num) 32 89 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7421971 5000000 32 89 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(89/32:ℝ)=(32/89:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_83 {p t : ℝ}
    (ha : (27/10:ℝ)≤p) (hb : p≤(89/32:ℝ)) (hc : (7/16:ℝ)≤t) (hd : t≤(1/2:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(27/10:ℝ)) (pu:=(89/32:ℝ)) (tl:=(7/16:ℝ)) (tu:=(1/2:ℝ))
    (A:=(13058079/10000000:ℝ)) (B:=(10236339/5000000:ℝ)) (CL:=(14843939/10000000:ℝ)) (CU:=(7510721/5000000:ℝ))
    (K:=(1:ℝ)) (L:=(100339/1000000:ℝ)) (U:=(325501/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(2100339/1000000:ℝ)) (X:=(13058079/10000000:ℝ))
        (by norm_num) 32 89 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13058079 10000000 2100339 1000000 89 32 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (100339/1000000:ℝ)+2=(2100339/1000000:ℝ) by norm_num, show 1/(89/32:ℝ)=(32/89:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(7/16:ℝ)) (X:=(100339/1000000:ℝ))
        (by norm_num) 89 32 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 100339 1000000 7 16 32 89 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5325501/5000000:ℝ)) (X:=(10236339/10000000:ℝ))
        (by norm_num) (by norm_num) 10 27 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5325501 5000000 10236339 10000000 10 27 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(325501/10000000:ℝ)=(5325501/5000000:ℝ) by norm_num, show 1/(27/10:ℝ)=(10/27:ℝ) by norm_num]
    rw [show (10236339/5000000:ℝ)=2*(10236339/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(9/32:ℝ)) (X:=(325501/10000000:ℝ))
        (by norm_num) (by norm_num) 27 10 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 9 32 325501 10000000 27 10 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(7/16:ℝ))/2=(9/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(14843939/10000000:ℝ))
        (by norm_num) 32 89 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14843939 10000000 3 1 89 32 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(89/32:ℝ)=(32/89:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7510721/5000000:ℝ))
        (by norm_num) (by norm_num) 10 27 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7510721 5000000 10 27 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(27/10:ℝ)=(10/27:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_84 {p t : ℝ}
    (ha : (89/32:ℝ)≤p) (hb : p≤(229/80:ℝ)) (hc : (3/8:ℝ)≤t) (hd : t≤(7/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(89/32:ℝ)) (pu:=(229/80:ℝ)) (tl:=(3/8:ℝ)) (tu:=(7/16:ℝ))
    (A:=(2574563/2000000:ℝ)) (B:=(2569049/1250000:ℝ)) (CL:=(14678439/10000000:ℝ)) (CU:=(7421971/5000000:ℝ))
    (K:=(10214779/10000000:ℝ)) (L:=(603481/10000000:ℝ)) (U:=(196799/5000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20603481/10000000:ℝ)) (X:=(2574563/2000000:ℝ))
        (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2574563 2000000 20603481 10000000 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (603481/10000000:ℝ)+2=(20603481/10000000:ℝ) by norm_num, show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3/8:ℝ)) (X:=(603481/10000000:ℝ))
        (by norm_num) 229 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 603481 10000000 3 8 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(2696799/2500000:ℝ)) (X:=(2569049/2500000:ℝ))
        (by norm_num) (by norm_num) 32 89 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2696799 2500000 2569049 2500000 32 89 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(196799/5000000:ℝ)=(2696799/2500000:ℝ) by norm_num, show 1/(89/32:ℝ)=(32/89:ℝ) by norm_num]
    rw [show (2569049/1250000:ℝ)=2*(2569049/2500000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(5/16:ℝ)) (X:=(196799/5000000:ℝ))
        (by norm_num) (by norm_num) 89 32 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5 16 196799 5000000 89 32 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(3/8:ℝ))/2=(5/16:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(14678439/10000000:ℝ))
        (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14678439 10000000 3 1 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7421971/5000000:ℝ))
        (by norm_num) (by norm_num) 32 89 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7421971 5000000 32 89 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(89/32:ℝ)=(32/89:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_85 {p t : ℝ}
    (ha : (27/10:ℝ)≤p) (hb : p≤(89/32:ℝ)) (hc : (3/8:ℝ)≤t) (hd : t≤(7/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(27/10:ℝ)) (pu:=(89/32:ℝ)) (tl:=(3/8:ℝ)) (tu:=(7/16:ℝ))
    (A:=(6489727/5000000:ℝ)) (B:=(10312113/5000000:ℝ)) (CL:=(14843939/10000000:ℝ)) (CU:=(7510721/5000000:ℝ))
    (K:=(1:ℝ)) (L:=(326771/5000000:ℝ)) (U:=(43261/1000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(10326771/5000000:ℝ)) (X:=(6489727/5000000:ℝ))
        (by norm_num) 32 89 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6489727 5000000 10326771 5000000 89 32 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (326771/5000000:ℝ)+2=(10326771/5000000:ℝ) by norm_num, show 1/(89/32:ℝ)=(32/89:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3/8:ℝ)) (X:=(326771/5000000:ℝ))
        (by norm_num) 89 32 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 326771 5000000 3 8 32 89 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(543261/500000:ℝ)) (X:=(10312113/10000000:ℝ))
        (by norm_num) (by norm_num) 10 27 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 543261 500000 10312113 10000000 10 27 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(43261/1000000:ℝ)=(543261/500000:ℝ) by norm_num, show 1/(27/10:ℝ)=(10/27:ℝ) by norm_num]
    rw [show (10312113/5000000:ℝ)=2*(10312113/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(5/16:ℝ)) (X:=(43261/1000000:ℝ))
        (by norm_num) (by norm_num) 27 10 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5 16 43261 1000000 27 10 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(3/8:ℝ))/2=(5/16:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(14843939/10000000:ℝ))
        (by norm_num) 32 89 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14843939 10000000 3 1 89 32 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(89/32:ℝ)=(32/89:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7510721/5000000:ℝ))
        (by norm_num) (by norm_num) 10 27 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7510721 5000000 10 27 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(27/10:ℝ)=(10/27:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_86 {p t : ℝ}
    (ha : (471/160:ℝ)≤p) (hb : p≤(121/40:ℝ)) (hc : (5/16:ℝ)≤t) (hd : t≤(3/8:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(471/160:ℝ)) (pu:=(121/40:ℝ)) (tl:=(5/16:ℝ)) (tu:=(3/8:ℝ))
    (A:=(3159121/2500000:ℝ)) (B:=(2571271/1250000:ℝ)) (CL:=(14378911/10000000:ℝ)) (CU:=(14523773/10000000:ℝ))
    (K:=(2675453/2500000:ℝ)) (L:=(74107/2500000:ℝ)) (U:=(53917/1250000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(5074107/2500000:ℝ)) (X:=(3159121/2500000:ℝ))
        (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3159121 2500000 5074107 2500000 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (74107/2500000:ℝ)+2=(5074107/2500000:ℝ) by norm_num, show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(5/16:ℝ)) (X:=(74107/2500000:ℝ))
        (by norm_num) 121 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 74107 2500000 5 16 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(678917/625000:ℝ)) (X:=(2571271/2500000:ℝ))
        (by norm_num) (by norm_num) 160 471 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 678917 625000 2571271 2500000 160 471 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(53917/1250000:ℝ)=(678917/625000:ℝ) by norm_num, show 1/(471/160:ℝ)=(160/471:ℝ) by norm_num]
    rw [show (2571271/1250000:ℝ)=2*(2571271/2500000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(11/32:ℝ)) (X:=(53917/1250000:ℝ))
        (by norm_num) (by norm_num) 471 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 11 32 53917 1250000 471 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(5/16:ℝ))/2=(11/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(14378911/10000000:ℝ))
        (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14378911 10000000 3 1 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(14523773/10000000:ℝ))
        (by norm_num) (by norm_num) 160 471 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 14523773 10000000 160 471 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(471/160:ℝ)=(160/471:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_87 {p t : ℝ}
    (ha : (229/80:ℝ)≤p) (hb : p≤(471/160:ℝ)) (hc : (5/16:ℝ)≤t) (hd : t≤(3/8:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(229/80:ℝ)) (pu:=(471/160:ℝ)) (tl:=(5/16:ℝ)) (tu:=(3/8:ℝ))
    (A:=(2544923/2000000:ℝ)) (B:=(10319117/5000000:ℝ)) (CL:=(1452377/1000000:ℝ)) (CU:=(7339221/5000000:ℝ))
    (K:=(10458211/10000000:ℝ)) (L:=(325809/10000000:ℝ)) (U:=(470431/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20325809/10000000:ℝ)) (X:=(2544923/2000000:ℝ))
        (by norm_num) 160 471 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2544923 2000000 20325809 10000000 471 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (325809/10000000:ℝ)+2=(20325809/10000000:ℝ) by norm_num, show 1/(471/160:ℝ)=(160/471:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(5/16:ℝ)) (X:=(325809/10000000:ℝ))
        (by norm_num) 471 160 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 325809 10000000 5 16 160 471 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5470431/5000000:ℝ)) (X:=(10319117/10000000:ℝ))
        (by norm_num) (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5470431 5000000 10319117 10000000 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(470431/10000000:ℝ)=(5470431/5000000:ℝ) by norm_num, show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    rw [show (10319117/5000000:ℝ)=2*(10319117/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(11/32:ℝ)) (X:=(470431/10000000:ℝ))
        (by norm_num) (by norm_num) 229 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 11 32 470431 10000000 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(5/16:ℝ))/2=(11/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(1452377/1000000:ℝ))
        (by norm_num) 160 471 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1452377 1000000 3 1 471 160 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(471/160:ℝ)=(160/471:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7339221/5000000:ℝ))
        (by norm_num) (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7339221 5000000 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_88 {p t : ℝ}
    (ha : (229/80:ℝ)≤p) (hb : p≤(121/40:ℝ)) (hc : (1/4:ℝ)≤t) (hd : t≤(5/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(229/80:ℝ)) (pu:=(121/40:ℝ)) (tl:=(1/4:ℝ)) (tu:=(5/16:ℝ))
    (A:=(2521293/2000000:ℝ)) (B:=(325191/156250:ℝ)) (CL:=(14378911/10000000:ℝ)) (CU:=(7339221/5000000:ℝ))
    (K:=(10458211/10000000:ℝ)) (L:=(75463/5000000:ℝ)) (U:=(150871/2500000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(10075463/5000000:ℝ)) (X:=(2521293/2000000:ℝ))
        (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2521293 2000000 10075463 5000000 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (75463/5000000:ℝ)+2=(10075463/5000000:ℝ) by norm_num, show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(1/4:ℝ)) (X:=(75463/5000000:ℝ))
        (by norm_num) 121 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 75463 5000000 1 4 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(1400871/1250000:ℝ)) (X:=(325191/312500:ℝ))
        (by norm_num) (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1400871 1250000 325191 312500 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(150871/2500000:ℝ)=(1400871/1250000:ℝ) by norm_num, show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    rw [show (325191/156250:ℝ)=2*(325191/312500:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3/8:ℝ)) (X:=(150871/2500000:ℝ))
        (by norm_num) (by norm_num) 229 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 8 150871 2500000 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(1/4:ℝ))/2=(3/8:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(14378911/10000000:ℝ))
        (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14378911 10000000 3 1 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7339221/5000000:ℝ))
        (by norm_num) (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7339221 5000000 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_89 {p t : ℝ}
    (ha : (89/32:ℝ)≤p) (hb : p≤(229/80:ℝ)) (hc : (5/16:ℝ)≤t) (hd : t≤(3/8:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(89/32:ℝ)) (pu:=(229/80:ℝ)) (tl:=(5/16:ℝ)) (tu:=(3/8:ℝ))
    (A:=(1602381/1250000:ℝ)) (B:=(2071493/1000000:ℝ)) (CL:=(14678439/10000000:ℝ)) (CU:=(7421971/5000000:ℝ))
    (K:=(10214779/10000000:ℝ)) (L:=(179051/5000000:ℝ)) (U:=(51307/1000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(10179051/5000000:ℝ)) (X:=(1602381/1250000:ℝ))
        (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1602381 1250000 10179051 5000000 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (179051/5000000:ℝ)+2=(10179051/5000000:ℝ) by norm_num, show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(5/16:ℝ)) (X:=(179051/5000000:ℝ))
        (by norm_num) 229 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 179051 5000000 5 16 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(551307/500000:ℝ)) (X:=(2071493/2000000:ℝ))
        (by norm_num) (by norm_num) 32 89 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 551307 500000 2071493 2000000 32 89 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(51307/1000000:ℝ)=(551307/500000:ℝ) by norm_num, show 1/(89/32:ℝ)=(32/89:ℝ) by norm_num]
    rw [show (2071493/1000000:ℝ)=2*(2071493/2000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(11/32:ℝ)) (X:=(51307/1000000:ℝ))
        (by norm_num) (by norm_num) 89 32 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 11 32 51307 1000000 89 32 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(5/16:ℝ))/2=(11/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(14678439/10000000:ℝ))
        (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14678439 10000000 3 1 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7421971/5000000:ℝ))
        (by norm_num) (by norm_num) 32 89 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7421971 5000000 32 89 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(89/32:ℝ)=(32/89:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_90 {p t : ℝ}
    (ha : (27/10:ℝ)≤p) (hb : p≤(89/32:ℝ)) (hc : (5/16:ℝ)≤t) (hd : t≤(3/8:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(27/10:ℝ)) (pu:=(89/32:ℝ)) (tl:=(5/16:ℝ)) (tu:=(3/8:ℝ))
    (A:=(12920479/10000000:ℝ)) (B:=(2600181/1250000:ℝ)) (CL:=(14843939/10000000:ℝ)) (CU:=(7510721/5000000:ℝ))
    (K:=(1:ℝ)) (L:=(78719/2000000:ℝ)) (U:=(559573/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(4078719/2000000:ℝ)) (X:=(12920479/10000000:ℝ))
        (by norm_num) 32 89 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12920479 10000000 4078719 2000000 89 32 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (78719/2000000:ℝ)+2=(4078719/2000000:ℝ) by norm_num, show 1/(89/32:ℝ)=(32/89:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(5/16:ℝ)) (X:=(78719/2000000:ℝ))
        (by norm_num) 89 32 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 78719 2000000 5 16 32 89 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5559573/5000000:ℝ)) (X:=(2600181/2500000:ℝ))
        (by norm_num) (by norm_num) 10 27 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5559573 5000000 2600181 2500000 10 27 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(559573/10000000:ℝ)=(5559573/5000000:ℝ) by norm_num, show 1/(27/10:ℝ)=(10/27:ℝ) by norm_num]
    rw [show (2600181/1250000:ℝ)=2*(2600181/2500000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(11/32:ℝ)) (X:=(559573/10000000:ℝ))
        (by norm_num) (by norm_num) 27 10 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 11 32 559573 10000000 27 10 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(5/16:ℝ))/2=(11/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(14843939/10000000:ℝ))
        (by norm_num) 32 89 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14843939 10000000 3 1 89 32 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(89/32:ℝ)=(32/89:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7510721/5000000:ℝ))
        (by norm_num) (by norm_num) 10 27 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7510721 5000000 10 27 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(27/10:ℝ)=(10/27:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_91 {p t : ℝ}
    (ha : (27/10:ℝ)≤p) (hb : p≤(229/80:ℝ)) (hc : (1/4:ℝ)≤t) (hd : t≤(5/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(27/10:ℝ)) (pu:=(229/80:ℝ)) (tl:=(1/4:ℝ)) (tu:=(5/16:ℝ))
    (A:=(6390881/5000000:ℝ)) (B:=(210051/100000:ℝ)) (CL:=(14678439/10000000:ℝ)) (CU:=(7510721/5000000:ℝ))
    (K:=(1:ℝ)) (L:=(9453/500000:ℝ)) (U:=(707759/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(1009453/500000:ℝ)) (X:=(6390881/5000000:ℝ))
        (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6390881 5000000 1009453 500000 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (9453/500000:ℝ)+2=(1009453/500000:ℝ) by norm_num, show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(1/4:ℝ)) (X:=(9453/500000:ℝ))
        (by norm_num) 229 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 9453 500000 1 4 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5707759/5000000:ℝ)) (X:=(210051/200000:ℝ))
        (by norm_num) (by norm_num) 10 27 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5707759 5000000 210051 200000 10 27 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(707759/10000000:ℝ)=(5707759/5000000:ℝ) by norm_num, show 1/(27/10:ℝ)=(10/27:ℝ) by norm_num]
    rw [show (210051/100000:ℝ)=2*(210051/200000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3/8:ℝ)) (X:=(707759/10000000:ℝ))
        (by norm_num) (by norm_num) 27 10 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 8 707759 10000000 27 10 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(1/4:ℝ))/2=(3/8:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(14678439/10000000:ℝ))
        (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14678439 10000000 3 1 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7510721/5000000:ℝ))
        (by norm_num) (by norm_num) 10 27 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7510721 5000000 10 27 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(27/10:ℝ)=(10/27:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_92 {p t : ℝ}
    (ha : (51/16:ℝ)≤p) (hb : p≤(67/20:ℝ)) (hc : (1/8:ℝ)≤t) (hd : t≤(1/4:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(51/16:ℝ)) (pu:=(67/20:ℝ)) (tl:=(1/8:ℝ)) (tu:=(1/4:ℝ))
    (A:=(12300443/10000000:ℝ)) (B:=(1042947/500000:ℝ)) (CL:=(1388111/1000000:ℝ)) (CU:=(14115139/10000000:ℝ))
    (K:=(357297/312500:ℝ)) (L:=(9431/10000000:ℝ)) (U:=(179291/2500000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20009431/10000000:ℝ)) (X:=(12300443/10000000:ℝ))
        (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12300443 10000000 20009431 10000000 67 20 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (9431/10000000:ℝ)+2=(20009431/10000000:ℝ) by norm_num, show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(1/8:ℝ)) (X:=(9431/10000000:ℝ))
        (by norm_num) 67 20 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 9431 10000000 1 8 20 67 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(1429291/1250000:ℝ)) (X:=(1042947/1000000:ℝ))
        (by norm_num) (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1429291 1250000 1042947 1000000 16 51 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(179291/2500000:ℝ)=(1429291/1250000:ℝ) by norm_num, show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    rw [show (1042947/500000:ℝ)=2*(1042947/1000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(7/16:ℝ)) (X:=(179291/2500000:ℝ))
        (by norm_num) (by norm_num) 51 16 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 7 16 179291 2500000 51 16 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(1/8:ℝ))/2=(7/16:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(1388111/1000000:ℝ))
        (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1388111 1000000 3 1 67 20 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(14115139/10000000:ℝ))
        (by norm_num) (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 14115139 10000000 16 51 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_93 {p t : ℝ}
    (ha : (121/40:ℝ)≤p) (hb : p≤(51/16:ℝ)) (hc : (3/16:ℝ)≤t) (hd : t≤(1/4:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(121/40:ℝ)) (pu:=(51/16:ℝ)) (tl:=(3/16:ℝ)) (tu:=(1/4:ℝ))
    (A:=(777407/625000:ℝ)) (B:=(416627/200000:ℝ)) (CL:=(220549/156250:ℝ)) (CU:=(7189457/5000000:ℝ))
    (K:=(10945569/10000000:ℝ)) (L:=(48159/10000000:ℝ)) (U:=(655543/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20048159/10000000:ℝ)) (X:=(777407/625000:ℝ))
        (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 777407 625000 20048159 10000000 51 16 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (48159/10000000:ℝ)+2=(20048159/10000000:ℝ) by norm_num, show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3/16:ℝ)) (X:=(48159/10000000:ℝ))
        (by norm_num) 51 16 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 48159 10000000 3 16 16 51 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5655543/5000000:ℝ)) (X:=(416627/400000:ℝ))
        (by norm_num) (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5655543 5000000 416627 400000 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(655543/10000000:ℝ)=(5655543/5000000:ℝ) by norm_num, show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    rw [show (416627/200000:ℝ)=2*(416627/400000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(13/32:ℝ)) (X:=(655543/10000000:ℝ))
        (by norm_num) (by norm_num) 121 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13 32 655543 10000000 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(3/16:ℝ))/2=(13/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(220549/156250:ℝ))
        (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 220549 156250 3 1 51 16 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7189457/5000000:ℝ))
        (by norm_num) (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7189457 5000000 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_94 {p t : ℝ}
    (ha : (121/40:ℝ)≤p) (hb : p≤(51/16:ℝ)) (hc : (1/8:ℝ)≤t) (hd : t≤(3/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(121/40:ℝ)) (pu:=(51/16:ℝ)) (tl:=(1/8:ℝ)) (tu:=(3/16:ℝ))
    (A:=(3107927/2500000:ℝ)) (B:=(2103001/1000000:ℝ)) (CL:=(220549/156250:ℝ)) (CU:=(7189457/5000000:ℝ))
    (K:=(10945569/10000000:ℝ)) (L:=(1653/1250000:ℝ)) (U:=(32811/400000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(2501653/1250000:ℝ)) (X:=(3107927/2500000:ℝ))
        (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3107927 2500000 2501653 1250000 51 16 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1653/1250000:ℝ)+2=(2501653/1250000:ℝ) by norm_num, show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(1/8:ℝ)) (X:=(1653/1250000:ℝ))
        (by norm_num) 51 16 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1653 1250000 1 8 16 51 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(232811/200000:ℝ)) (X:=(2103001/2000000:ℝ))
        (by norm_num) (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 232811 200000 2103001 2000000 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(32811/400000:ℝ)=(232811/200000:ℝ) by norm_num, show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    rw [show (2103001/1000000:ℝ)=2*(2103001/2000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(7/16:ℝ)) (X:=(32811/400000:ℝ))
        (by norm_num) (by norm_num) 121 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 7 16 32811 400000 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(1/8:ℝ))/2=(7/16:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(220549/156250:ℝ))
        (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 220549 156250 3 1 51 16 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7189457/5000000:ℝ))
        (by norm_num) (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7189457 5000000 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_95 {p t : ℝ}
    (ha : (51/16:ℝ)≤p) (hb : p≤(67/20:ℝ)) (hc : (0:ℝ)≤t) (hd : t≤(1/8:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(51/16:ℝ)) (pu:=(67/20:ℝ)) (tl:=(0:ℝ)) (tu:=(1/8:ℝ))
    (A:=(1537339/1250000:ℝ)) (B:=(2660609/1250000:ℝ)) (CL:=(1388111/1000000:ℝ)) (CU:=(14115139/10000000:ℝ))
    (K:=(357297/312500:ℝ)) (L:=(0:ℝ)) (U:=(1097659/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(2:ℝ)) (X:=(1537339/1250000:ℝ))
        (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1537339 1250000 2 1 67 20 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (0:ℝ)+2=(2:ℝ) by norm_num, show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(0:ℝ)) (X:=(0:ℝ))
        (by norm_num) 67 20 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 0 1 0 1 20 67 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(6097659/5000000:ℝ)) (X:=(2660609/2500000:ℝ))
        (by norm_num) (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6097659 5000000 2660609 2500000 16 51 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(1097659/10000000:ℝ)=(6097659/5000000:ℝ) by norm_num, show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    rw [show (2660609/1250000:ℝ)=2*(2660609/2500000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(1/2:ℝ)) (X:=(1097659/10000000:ℝ))
        (by norm_num) (by norm_num) 51 16 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1 2 1097659 10000000 51 16 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(0:ℝ))/2=(1/2:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(1388111/1000000:ℝ))
        (by norm_num) 20 67 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1388111 1000000 3 1 67 20 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(67/20:ℝ)=(20/67:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(14115139/10000000:ℝ))
        (by norm_num) (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 14115139 10000000 16 51 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_96 {p t : ℝ}
    (ha : (121/40:ℝ)≤p) (hb : p≤(51/16:ℝ)) (hc : (0:ℝ)≤t) (hd : t≤(1/8:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(121/40:ℝ)) (pu:=(51/16:ℝ)) (tl:=(0:ℝ)) (tu:=(1/8:ℝ))
    (A:=(1242913/1000000:ℝ)) (B:=(5376657/2500000:ℝ)) (CL:=(220549/156250:ℝ)) (CU:=(7189457/5000000:ℝ))
    (K:=(10945569/10000000:ℝ)) (L:=(0:ℝ)) (U:=(1228527/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(2:ℝ)) (X:=(1242913/1000000:ℝ))
        (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1242913 1000000 2 1 51 16 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (0:ℝ)+2=(2:ℝ) by norm_num, show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(0:ℝ)) (X:=(0:ℝ))
        (by norm_num) 51 16 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 0 1 0 1 16 51 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(6228527/5000000:ℝ)) (X:=(5376657/5000000:ℝ))
        (by norm_num) (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6228527 5000000 5376657 5000000 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(1228527/10000000:ℝ)=(6228527/5000000:ℝ) by norm_num, show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    rw [show (5376657/2500000:ℝ)=2*(5376657/5000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(1/2:ℝ)) (X:=(1228527/10000000:ℝ))
        (by norm_num) (by norm_num) 121 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1 2 1228527 10000000 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(0:ℝ))/2=(1/2:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(220549/156250:ℝ))
        (by norm_num) 16 51 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 220549 156250 3 1 51 16 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(51/16:ℝ)=(16/51:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7189457/5000000:ℝ))
        (by norm_num) (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7189457 5000000 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_97 {p t : ℝ}
    (ha : (229/80:ℝ)≤p) (hb : p≤(121/40:ℝ)) (hc : (3/16:ℝ)≤t) (hd : t≤(1/4:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(229/80:ℝ)) (pu:=(121/40:ℝ)) (tl:=(3/16:ℝ)) (tu:=(1/4:ℝ))
    (A:=(12588299/10000000:ℝ)) (B:=(1050603/500000:ℝ)) (CL:=(14378911/10000000:ℝ)) (CU:=(7339221/5000000:ℝ))
    (K:=(10458211/10000000:ℝ)) (L:=(12643/2000000:ℝ)) (U:=(379439/5000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(4012643/2000000:ℝ)) (X:=(12588299/10000000:ℝ))
        (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12588299 10000000 4012643 2000000 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (12643/2000000:ℝ)+2=(4012643/2000000:ℝ) by norm_num, show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3/16:ℝ)) (X:=(12643/2000000:ℝ))
        (by norm_num) 121 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12643 2000000 3 16 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(2879439/2500000:ℝ)) (X:=(1050603/1000000:ℝ))
        (by norm_num) (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2879439 2500000 1050603 1000000 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(379439/5000000:ℝ)=(2879439/2500000:ℝ) by norm_num, show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    rw [show (1050603/500000:ℝ)=2*(1050603/1000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(13/32:ℝ)) (X:=(379439/5000000:ℝ))
        (by norm_num) (by norm_num) 229 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13 32 379439 5000000 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(3/16:ℝ))/2=(13/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(14378911/10000000:ℝ))
        (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14378911 10000000 3 1 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7339221/5000000:ℝ))
        (by norm_num) (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7339221 5000000 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_98 {p t : ℝ}
    (ha : (229/80:ℝ)≤p) (hb : p≤(121/40:ℝ)) (hc : (1/8:ℝ)≤t) (hd : t≤(3/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(229/80:ℝ)) (pu:=(121/40:ℝ)) (tl:=(1/8:ℝ)) (tu:=(3/16:ℝ))
    (A:=(6289513/5000000:ℝ)) (B:=(10619183/5000000:ℝ)) (CL:=(14378911/10000000:ℝ)) (CU:=(7339221/5000000:ℝ))
    (K:=(10458211/10000000:ℝ)) (L:=(927/500000:ℝ)) (U:=(938211/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(1000927/500000:ℝ)) (X:=(6289513/5000000:ℝ))
        (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6289513 5000000 1000927 500000 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (927/500000:ℝ)+2=(1000927/500000:ℝ) by norm_num, show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(1/8:ℝ)) (X:=(927/500000:ℝ))
        (by norm_num) 121 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 927 500000 1 8 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(5938211/5000000:ℝ)) (X:=(10619183/10000000:ℝ))
        (by norm_num) (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 5938211 5000000 10619183 10000000 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(938211/10000000:ℝ)=(5938211/5000000:ℝ) by norm_num, show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    rw [show (10619183/5000000:ℝ)=2*(10619183/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(7/16:ℝ)) (X:=(938211/10000000:ℝ))
        (by norm_num) (by norm_num) 229 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 7 16 938211 10000000 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(1/8:ℝ))/2=(7/16:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(14378911/10000000:ℝ))
        (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14378911 10000000 3 1 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7339221/5000000:ℝ))
        (by norm_num) (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7339221 5000000 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_99 {p t : ℝ}
    (ha : (27/10:ℝ)≤p) (hb : p≤(229/80:ℝ)) (hc : (3/16:ℝ)≤t) (hd : t≤(1/4:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(27/10:ℝ)) (pu:=(229/80:ℝ)) (tl:=(3/16:ℝ)) (tu:=(1/4:ℝ))
    (A:=(12758259/10000000:ℝ)) (B:=(1327229/625000:ℝ)) (CL:=(14678439/10000000:ℝ)) (CU:=(7510721/5000000:ℝ))
    (K:=(1:ℝ)) (L:=(82977/10000000:ℝ)) (U:=(439251/5000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20082977/10000000:ℝ)) (X:=(12758259/10000000:ℝ))
        (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12758259 10000000 20082977 10000000 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (82977/10000000:ℝ)+2=(20082977/10000000:ℝ) by norm_num, show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3/16:ℝ)) (X:=(82977/10000000:ℝ))
        (by norm_num) 229 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 82977 10000000 3 16 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(2939251/2500000:ℝ)) (X:=(1327229/1250000:ℝ))
        (by norm_num) (by norm_num) 10 27 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 2939251 2500000 1327229 1250000 10 27 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(439251/5000000:ℝ)=(2939251/2500000:ℝ) by norm_num, show 1/(27/10:ℝ)=(10/27:ℝ) by norm_num]
    rw [show (1327229/625000:ℝ)=2*(1327229/1250000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(13/32:ℝ)) (X:=(439251/5000000:ℝ))
        (by norm_num) (by norm_num) 27 10 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 13 32 439251 5000000 27 10 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(3/16:ℝ))/2=(13/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(14678439/10000000:ℝ))
        (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14678439 10000000 3 1 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7510721/5000000:ℝ))
        (by norm_num) (by norm_num) 10 27 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7510721 5000000 10 27 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(27/10:ℝ)=(10/27:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_100 {p t : ℝ}
    (ha : (27/10:ℝ)≤p) (hb : p≤(229/80:ℝ)) (hc : (1/8:ℝ)≤t) (hd : t≤(3/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(27/10:ℝ)) (pu:=(229/80:ℝ)) (tl:=(1/8:ℝ)) (tu:=(3/16:ℝ))
    (A:=(12745601/10000000:ℝ)) (B:=(10746681/5000000:ℝ)) (CL:=(14678439/10000000:ℝ)) (CU:=(7510721/5000000:ℝ))
    (K:=(1:ℝ)) (L:=(12997/5000000:ℝ)) (U:=(1073103/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(10012997/5000000:ℝ)) (X:=(12745601/10000000:ℝ))
        (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12745601 10000000 10012997 5000000 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (12997/5000000:ℝ)+2=(10012997/5000000:ℝ) by norm_num, show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(1/8:ℝ)) (X:=(12997/5000000:ℝ))
        (by norm_num) 229 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12997 5000000 1 8 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(6073103/5000000:ℝ)) (X:=(10746681/10000000:ℝ))
        (by norm_num) (by norm_num) 10 27 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6073103 5000000 10746681 10000000 10 27 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(1073103/10000000:ℝ)=(6073103/5000000:ℝ) by norm_num, show 1/(27/10:ℝ)=(10/27:ℝ) by norm_num]
    rw [show (10746681/5000000:ℝ)=2*(10746681/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(7/16:ℝ)) (X:=(1073103/10000000:ℝ))
        (by norm_num) (by norm_num) 27 10 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 7 16 1073103 10000000 27 10 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(1/8:ℝ))/2=(7/16:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(14678439/10000000:ℝ))
        (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14678439 10000000 3 1 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7510721/5000000:ℝ))
        (by norm_num) (by norm_num) 10 27 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7510721 5000000 10 27 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(27/10:ℝ)=(10/27:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_101 {p t : ℝ}
    (ha : (229/80:ℝ)≤p) (hb : p≤(121/40:ℝ)) (hc : (1/16:ℝ)≤t) (hd : t≤(1/8:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(229/80:ℝ)) (pu:=(121/40:ℝ)) (tl:=(1/16:ℝ)) (tu:=(1/8:ℝ))
    (A:=(12575647/10000000:ℝ)) (B:=(42983/20000:ℝ)) (CL:=(14378911/10000000:ℝ)) (CU:=(7339221/5000000:ℝ))
    (K:=(10458211/10000000:ℝ)) (L:=(569/2500000:ℝ)) (U:=(1143063/10000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(5000569/2500000:ℝ)) (X:=(12575647/10000000:ℝ))
        (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12575647 10000000 5000569 2500000 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (569/2500000:ℝ)+2=(5000569/2500000:ℝ) by norm_num, show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(1/16:ℝ)) (X:=(569/2500000:ℝ))
        (by norm_num) 121 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 569 2500000 1 16 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(6143063/5000000:ℝ)) (X:=(42983/40000:ℝ))
        (by norm_num) (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6143063 5000000 42983 40000 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(1143063/10000000:ℝ)=(6143063/5000000:ℝ) by norm_num, show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    rw [show (42983/20000:ℝ)=2*(42983/40000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(15/32:ℝ)) (X:=(1143063/10000000:ℝ))
        (by norm_num) (by norm_num) 229 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 15 32 1143063 10000000 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(1/16:ℝ))/2=(15/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(14378911/10000000:ℝ))
        (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14378911 10000000 3 1 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7339221/5000000:ℝ))
        (by norm_num) (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7339221 5000000 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_102 {p t : ℝ}
    (ha : (229/80:ℝ)≤p) (hb : p≤(121/40:ℝ)) (hc : (0:ℝ)≤t) (hd : t≤(1/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(229/80:ℝ)) (pu:=(121/40:ℝ)) (tl:=(0:ℝ)) (tu:=(1/16:ℝ))
    (A:=(6287587/5000000:ℝ)) (B:=(5442889/2500000:ℝ)) (CL:=(14378911/10000000:ℝ)) (CU:=(7339221/5000000:ℝ))
    (K:=(10458211/10000000:ℝ)) (L:=(0:ℝ)) (U:=(687499/5000000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(2:ℝ)) (X:=(6287587/5000000:ℝ))
        (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6287587 5000000 2 1 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (0:ℝ)+2=(2:ℝ) by norm_num, show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(0:ℝ)) (X:=(0:ℝ))
        (by norm_num) 121 40 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 0 1 0 1 40 121 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(3187499/2500000:ℝ)) (X:=(5442889/5000000:ℝ))
        (by norm_num) (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3187499 2500000 5442889 5000000 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(687499/5000000:ℝ)=(3187499/2500000:ℝ) by norm_num, show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    rw [show (5442889/2500000:ℝ)=2*(5442889/5000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(1/2:ℝ)) (X:=(687499/5000000:ℝ))
        (by norm_num) (by norm_num) 229 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1 2 687499 5000000 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(0:ℝ))/2=(1/2:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(14378911/10000000:ℝ))
        (by norm_num) 40 121 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14378911 10000000 3 1 121 40 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(121/40:ℝ)=(40/121:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7339221/5000000:ℝ))
        (by norm_num) (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7339221 5000000 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_103 {p t : ℝ}
    (ha : (27/10:ℝ)≤p) (hb : p≤(229/80:ℝ)) (hc : (1/16:ℝ)≤t) (hd : t≤(1/8:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(27/10:ℝ)) (pu:=(229/80:ℝ)) (tl:=(1/16:ℝ)) (tu:=(1/8:ℝ))
    (A:=(6370307/5000000:ℝ)) (B:=(10889081/5000000:ℝ)) (CL:=(14678439/10000000:ℝ)) (CU:=(7510721/5000000:ℝ))
    (K:=(1:ℝ)) (L:=(3573/10000000:ℝ)) (U:=(40401/312500:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(20003573/10000000:ℝ)) (X:=(6370307/5000000:ℝ))
        (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 6370307 5000000 20003573 10000000 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (3573/10000000:ℝ)+2=(20003573/10000000:ℝ) by norm_num, show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(1/16:ℝ)) (X:=(3573/10000000:ℝ))
        (by norm_num) 229 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3573 10000000 1 16 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(196651/156250:ℝ)) (X:=(10889081/10000000:ℝ))
        (by norm_num) (by norm_num) 10 27 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 196651 156250 10889081 10000000 10 27 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(40401/312500:ℝ)=(196651/156250:ℝ) by norm_num, show 1/(27/10:ℝ)=(10/27:ℝ) by norm_num]
    rw [show (10889081/5000000:ℝ)=2*(10889081/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(15/32:ℝ)) (X:=(40401/312500:ℝ))
        (by norm_num) (by norm_num) 27 10 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 15 32 40401 312500 27 10 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(1/16:ℝ))/2=(15/32:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(14678439/10000000:ℝ))
        (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14678439 10000000 3 1 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7510721/5000000:ℝ))
        (by norm_num) (by norm_num) 10 27 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7510721 5000000 10 27 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(27/10:ℝ)=(10/27:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

private theorem cyclic_tile_104 {p t : ℝ}
    (ha : (27/10:ℝ)≤p) (hb : p≤(229/80:ℝ)) (hc : (0:ℝ)≤t) (hd : t≤(1/16:ℝ)) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  apply small_cyclic_from_supports (pl:=(27/10:ℝ)) (pu:=(229/80:ℝ)) (tl:=(0:ℝ)) (tu:=(1/16:ℝ))
    (A:=(12739819/10000000:ℝ)) (B:=(11044901/5000000:ℝ)) (CL:=(14678439/10000000:ℝ)) (CU:=(7510721/5000000:ℝ))
    (K:=(1:ℝ)) (L:=(0:ℝ)) (U:=(384733/2500000:ℝ))
    (by norm_num) ha hb (by norm_num) hc hd (by norm_num)
  · have H := le_rpow_of_pow_le (x:=(2:ℝ)) (X:=(12739819/10000000:ℝ))
        (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 12739819 10000000 2 1 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (0:ℝ)+2=(2:ℝ) by norm_num, show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(0:ℝ)) (X:=(0:ℝ))
        (by norm_num) 229 80 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 0 1 0 1 80 229 (by norm_num) (by norm_num) (by decide +kernel)))
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · have H := rpow_le_of_pow_le (x:=(1634733/1250000:ℝ)) (X:=(11044901/10000000:ℝ))
        (by norm_num) (by norm_num) 10 27 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1634733 1250000 11044901 10000000 10 27 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1+2*(384733/2500000:ℝ)=(1634733/1250000:ℝ) by norm_num, show 1/(27/10:ℝ)=(10/27:ℝ) by norm_num]
    rw [show (11044901/5000000:ℝ)=2*(11044901/10000000:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(1/2:ℝ)) (X:=(384733/2500000:ℝ))
        (by norm_num) (by norm_num) 27 10 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 1 2 384733 2500000 27 10 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show (1-(0:ℝ))/2=(1/2:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := le_rpow_of_pow_le (x:=(3:ℝ)) (X:=(14678439/10000000:ℝ))
        (by norm_num) 80 229 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 14678439 10000000 3 1 229 80 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(229/80:ℝ)=(80/229:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · have H := rpow_le_of_pow_le (x:=(3:ℝ)) (X:=(7510721/5000000:ℝ))
        (by norm_num) (by norm_num) 10 27 (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using (rational_pow_le 3 1 7510721 5000000 10 27 (by norm_num) (by norm_num) (by decide +kernel)))
    rw [show 1/(27/10:ℝ)=(10/27:ℝ) by norm_num]
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using H
  · norm_num
  · norm_num
  · norm_num [max_def]
  · norm_num

theorem cyclic_slice_small {p t : ℝ} (hp : (27/10:ℝ)≤p) (hp4 : p≤4)
    (ht : 0≤t) (htH : t≤1/2) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  by_cases h0 : p≤(67/20:ℝ)
  ·
    by_cases h1 : t≤(1/4:ℝ)
    ·
      by_cases h2 : p≤(121/40:ℝ)
      ·
        by_cases h3 : t≤(1/8:ℝ)
        ·
          by_cases h4 : p≤(229/80:ℝ)
          ·
            by_cases h5 : t≤(1/16:ℝ)
            ·
              exact cyclic_tile_104 hp h4 ht h5
            ·
              exact cyclic_tile_103 hp h4 (le_of_not_ge h5) h3
          ·
            by_cases h5 : t≤(1/16:ℝ)
            ·
              exact cyclic_tile_102 (le_of_not_ge h4) h2 ht h5
            ·
              exact cyclic_tile_101 (le_of_not_ge h4) h2 (le_of_not_ge h5) h3
        ·
          by_cases h4 : p≤(229/80:ℝ)
          ·
            by_cases h5 : t≤(3/16:ℝ)
            ·
              exact cyclic_tile_100 hp h4 (le_of_not_ge h3) h5
            ·
              exact cyclic_tile_99 hp h4 (le_of_not_ge h5) h1
          ·
            by_cases h5 : t≤(3/16:ℝ)
            ·
              exact cyclic_tile_98 (le_of_not_ge h4) h2 (le_of_not_ge h3) h5
            ·
              exact cyclic_tile_97 (le_of_not_ge h4) h2 (le_of_not_ge h5) h1
      ·
        by_cases h3 : t≤(1/8:ℝ)
        ·
          by_cases h4 : p≤(51/16:ℝ)
          ·
            exact cyclic_tile_96 (le_of_not_ge h2) h4 ht h3
          ·
            exact cyclic_tile_95 (le_of_not_ge h4) h0 ht h3
        ·
          by_cases h4 : p≤(51/16:ℝ)
          ·
            by_cases h5 : t≤(3/16:ℝ)
            ·
              exact cyclic_tile_94 (le_of_not_ge h2) h4 (le_of_not_ge h3) h5
            ·
              exact cyclic_tile_93 (le_of_not_ge h2) h4 (le_of_not_ge h5) h1
          ·
            exact cyclic_tile_92 (le_of_not_ge h4) h0 (le_of_not_ge h3) h1
    ·
      by_cases h2 : p≤(121/40:ℝ)
      ·
        by_cases h3 : t≤(3/8:ℝ)
        ·
          by_cases h4 : p≤(229/80:ℝ)
          ·
            by_cases h5 : t≤(5/16:ℝ)
            ·
              exact cyclic_tile_91 hp h4 (le_of_not_ge h1) h5
            ·
              by_cases h6 : p≤(89/32:ℝ)
              ·
                exact cyclic_tile_90 hp h6 (le_of_not_ge h5) h3
              ·
                exact cyclic_tile_89 (le_of_not_ge h6) h4 (le_of_not_ge h5) h3
          ·
            by_cases h5 : t≤(5/16:ℝ)
            ·
              exact cyclic_tile_88 (le_of_not_ge h4) h2 (le_of_not_ge h1) h5
            ·
              by_cases h6 : p≤(471/160:ℝ)
              ·
                exact cyclic_tile_87 (le_of_not_ge h4) h6 (le_of_not_ge h5) h3
              ·
                exact cyclic_tile_86 (le_of_not_ge h6) h2 (le_of_not_ge h5) h3
        ·
          by_cases h4 : p≤(229/80:ℝ)
          ·
            by_cases h5 : t≤(7/16:ℝ)
            ·
              by_cases h6 : p≤(89/32:ℝ)
              ·
                exact cyclic_tile_85 hp h6 (le_of_not_ge h3) h5
              ·
                exact cyclic_tile_84 (le_of_not_ge h6) h4 (le_of_not_ge h3) h5
            ·
              by_cases h6 : p≤(89/32:ℝ)
              ·
                exact cyclic_tile_83 hp h6 (le_of_not_ge h5) htH
              ·
                by_cases h7 : t≤(15/32:ℝ)
                ·
                  exact cyclic_tile_82 (le_of_not_ge h6) h4 (le_of_not_ge h5) h7
                ·
                  exact cyclic_tile_81 (le_of_not_ge h6) h4 (le_of_not_ge h7) htH
          ·
            by_cases h5 : t≤(7/16:ℝ)
            ·
              by_cases h6 : p≤(471/160:ℝ)
              ·
                exact cyclic_tile_80 (le_of_not_ge h4) h6 (le_of_not_ge h3) h5
              ·
                exact cyclic_tile_79 (le_of_not_ge h6) h2 (le_of_not_ge h3) h5
            ·
              by_cases h6 : p≤(471/160:ℝ)
              ·
                by_cases h7 : t≤(15/32:ℝ)
                ·
                  exact cyclic_tile_78 (le_of_not_ge h4) h6 (le_of_not_ge h5) h7
                ·
                  exact cyclic_tile_77 (le_of_not_ge h4) h6 (le_of_not_ge h7) htH
              ·
                by_cases h7 : t≤(15/32:ℝ)
                ·
                  exact cyclic_tile_76 (le_of_not_ge h6) h2 (le_of_not_ge h5) h7
                ·
                  exact cyclic_tile_75 (le_of_not_ge h6) h2 (le_of_not_ge h7) htH
      ·
        by_cases h3 : t≤(3/8:ℝ)
        ·
          by_cases h4 : p≤(51/16:ℝ)
          ·
            by_cases h5 : t≤(5/16:ℝ)
            ·
              exact cyclic_tile_74 (le_of_not_ge h2) h4 (le_of_not_ge h1) h5
            ·
              exact cyclic_tile_73 (le_of_not_ge h2) h4 (le_of_not_ge h5) h3
          ·
            by_cases h5 : t≤(5/16:ℝ)
            ·
              exact cyclic_tile_72 (le_of_not_ge h4) h0 (le_of_not_ge h1) h5
            ·
              exact cyclic_tile_71 (le_of_not_ge h4) h0 (le_of_not_ge h5) h3
        ·
          by_cases h4 : p≤(51/16:ℝ)
          ·
            by_cases h5 : t≤(7/16:ℝ)
            ·
              by_cases h6 : p≤(497/160:ℝ)
              ·
                exact cyclic_tile_70 (le_of_not_ge h2) h6 (le_of_not_ge h3) h5
              ·
                exact cyclic_tile_69 (le_of_not_ge h6) h4 (le_of_not_ge h3) h5
            ·
              by_cases h6 : p≤(497/160:ℝ)
              ·
                by_cases h7 : t≤(15/32:ℝ)
                ·
                  exact cyclic_tile_68 (le_of_not_ge h2) h6 (le_of_not_ge h5) h7
                ·
                  exact cyclic_tile_67 (le_of_not_ge h2) h6 (le_of_not_ge h7) htH
              ·
                by_cases h7 : t≤(15/32:ℝ)
                ·
                  exact cyclic_tile_66 (le_of_not_ge h6) h4 (le_of_not_ge h5) h7
                ·
                  exact cyclic_tile_65 (le_of_not_ge h6) h4 (le_of_not_ge h7) htH
          ·
            by_cases h5 : t≤(7/16:ℝ)
            ·
              by_cases h6 : p≤(523/160:ℝ)
              ·
                exact cyclic_tile_64 (le_of_not_ge h4) h6 (le_of_not_ge h3) h5
              ·
                exact cyclic_tile_63 (le_of_not_ge h6) h0 (le_of_not_ge h3) h5
            ·
              by_cases h6 : p≤(523/160:ℝ)
              ·
                by_cases h7 : t≤(15/32:ℝ)
                ·
                  exact cyclic_tile_62 (le_of_not_ge h4) h6 (le_of_not_ge h5) h7
                ·
                  exact cyclic_tile_61 (le_of_not_ge h4) h6 (le_of_not_ge h7) htH
              ·
                by_cases h7 : t≤(15/32:ℝ)
                ·
                  exact cyclic_tile_60 (le_of_not_ge h6) h0 (le_of_not_ge h5) h7
                ·
                  exact cyclic_tile_59 (le_of_not_ge h6) h0 (le_of_not_ge h7) htH
  ·
    by_cases h1 : t≤(1/4:ℝ)
    ·
      by_cases h2 : p≤(147/40:ℝ)
      ·
        by_cases h3 : t≤(1/8:ℝ)
        ·
          by_cases h4 : p≤(281/80:ℝ)
          ·
            exact cyclic_tile_58 (le_of_not_ge h0) h4 ht h3
          ·
            exact cyclic_tile_57 (le_of_not_ge h4) h2 ht h3
        ·
          by_cases h4 : p≤(281/80:ℝ)
          ·
            exact cyclic_tile_56 (le_of_not_ge h0) h4 (le_of_not_ge h3) h1
          ·
            exact cyclic_tile_55 (le_of_not_ge h4) h2 (le_of_not_ge h3) h1
      ·
        by_cases h3 : t≤(1/8:ℝ)
        ·
          exact cyclic_tile_54 (le_of_not_ge h2) hp4 ht h3
        ·
          exact cyclic_tile_53 (le_of_not_ge h2) hp4 (le_of_not_ge h3) h1
    ·
      by_cases h2 : p≤(147/40:ℝ)
      ·
        by_cases h3 : t≤(3/8:ℝ)
        ·
          by_cases h4 : p≤(281/80:ℝ)
          ·
            by_cases h5 : t≤(5/16:ℝ)
            ·
              exact cyclic_tile_52 (le_of_not_ge h0) h4 (le_of_not_ge h1) h5
            ·
              exact cyclic_tile_51 (le_of_not_ge h0) h4 (le_of_not_ge h5) h3
          ·
            by_cases h5 : t≤(5/16:ℝ)
            ·
              exact cyclic_tile_50 (le_of_not_ge h4) h2 (le_of_not_ge h1) h5
            ·
              exact cyclic_tile_49 (le_of_not_ge h4) h2 (le_of_not_ge h5) h3
        ·
          by_cases h4 : p≤(281/80:ℝ)
          ·
            by_cases h5 : t≤(7/16:ℝ)
            ·
              by_cases h6 : p≤(549/160:ℝ)
              ·
                exact cyclic_tile_48 (le_of_not_ge h0) h6 (le_of_not_ge h3) h5
              ·
                exact cyclic_tile_47 (le_of_not_ge h6) h4 (le_of_not_ge h3) h5
            ·
              by_cases h6 : p≤(549/160:ℝ)
              ·
                by_cases h7 : t≤(15/32:ℝ)
                ·
                  exact cyclic_tile_46 (le_of_not_ge h0) h6 (le_of_not_ge h5) h7
                ·
                  exact cyclic_tile_45 (le_of_not_ge h0) h6 (le_of_not_ge h7) htH
              ·
                by_cases h7 : t≤(15/32:ℝ)
                ·
                  exact cyclic_tile_44 (le_of_not_ge h6) h4 (le_of_not_ge h5) h7
                ·
                  by_cases h8 : p≤(1111/320:ℝ)
                  ·
                    exact cyclic_tile_43 (le_of_not_ge h6) h8 (le_of_not_ge h7) htH
                  ·
                    exact cyclic_tile_42 (le_of_not_ge h8) h4 (le_of_not_ge h7) htH
          ·
            by_cases h5 : t≤(7/16:ℝ)
            ·
              by_cases h6 : p≤(115/32:ℝ)
              ·
                exact cyclic_tile_41 (le_of_not_ge h4) h6 (le_of_not_ge h3) h5
              ·
                exact cyclic_tile_40 (le_of_not_ge h6) h2 (le_of_not_ge h3) h5
            ·
              by_cases h6 : p≤(115/32:ℝ)
              ·
                by_cases h7 : t≤(15/32:ℝ)
                ·
                  exact cyclic_tile_39 (le_of_not_ge h4) h6 (le_of_not_ge h5) h7
                ·
                  by_cases h8 : p≤(1137/320:ℝ)
                  ·
                    exact cyclic_tile_38 (le_of_not_ge h4) h8 (le_of_not_ge h7) htH
                  ·
                    exact cyclic_tile_37 (le_of_not_ge h8) h6 (le_of_not_ge h7) htH
              ·
                by_cases h7 : t≤(15/32:ℝ)
                ·
                  exact cyclic_tile_36 (le_of_not_ge h6) h2 (le_of_not_ge h5) h7
                ·
                  by_cases h8 : p≤(1163/320:ℝ)
                  ·
                    exact cyclic_tile_35 (le_of_not_ge h6) h8 (le_of_not_ge h7) htH
                  ·
                    exact cyclic_tile_34 (le_of_not_ge h8) h2 (le_of_not_ge h7) htH
      ·
        by_cases h3 : t≤(3/8:ℝ)
        ·
          by_cases h4 : p≤(307/80:ℝ)
          ·
            by_cases h5 : t≤(5/16:ℝ)
            ·
              exact cyclic_tile_33 (le_of_not_ge h2) h4 (le_of_not_ge h1) h5
            ·
              exact cyclic_tile_32 (le_of_not_ge h2) h4 (le_of_not_ge h5) h3
          ·
            by_cases h5 : t≤(5/16:ℝ)
            ·
              exact cyclic_tile_31 (le_of_not_ge h4) hp4 (le_of_not_ge h1) h5
            ·
              exact cyclic_tile_30 (le_of_not_ge h4) hp4 (le_of_not_ge h5) h3
        ·
          by_cases h4 : p≤(307/80:ℝ)
          ·
            by_cases h5 : t≤(7/16:ℝ)
            ·
              by_cases h6 : p≤(601/160:ℝ)
              ·
                exact cyclic_tile_29 (le_of_not_ge h2) h6 (le_of_not_ge h3) h5
              ·
                exact cyclic_tile_28 (le_of_not_ge h6) h4 (le_of_not_ge h3) h5
            ·
              by_cases h6 : p≤(601/160:ℝ)
              ·
                by_cases h7 : t≤(15/32:ℝ)
                ·
                  exact cyclic_tile_27 (le_of_not_ge h2) h6 (le_of_not_ge h5) h7
                ·
                  by_cases h8 : p≤(1189/320:ℝ)
                  ·
                    exact cyclic_tile_26 (le_of_not_ge h2) h8 (le_of_not_ge h7) htH
                  ·
                    by_cases h9 : t≤(31/64:ℝ)
                    ·
                      exact cyclic_tile_25 (le_of_not_ge h8) h6 (le_of_not_ge h7) h9
                    ·
                      exact cyclic_tile_24 (le_of_not_ge h8) h6 (le_of_not_ge h9) htH
              ·
                by_cases h7 : t≤(15/32:ℝ)
                ·
                  exact cyclic_tile_23 (le_of_not_ge h6) h4 (le_of_not_ge h5) h7
                ·
                  by_cases h8 : p≤(243/64:ℝ)
                  ·
                    by_cases h9 : t≤(31/64:ℝ)
                    ·
                      exact cyclic_tile_22 (le_of_not_ge h6) h8 (le_of_not_ge h7) h9
                    ·
                      exact cyclic_tile_21 (le_of_not_ge h6) h8 (le_of_not_ge h9) htH
                  ·
                    by_cases h9 : t≤(31/64:ℝ)
                    ·
                      exact cyclic_tile_20 (le_of_not_ge h8) h4 (le_of_not_ge h7) h9
                    ·
                      exact cyclic_tile_19 (le_of_not_ge h8) h4 (le_of_not_ge h9) htH
          ·
            by_cases h5 : t≤(7/16:ℝ)
            ·
              by_cases h6 : p≤(627/160:ℝ)
              ·
                exact cyclic_tile_18 (le_of_not_ge h4) h6 (le_of_not_ge h3) h5
              ·
                exact cyclic_tile_17 (le_of_not_ge h6) hp4 (le_of_not_ge h3) h5
            ·
              by_cases h6 : p≤(627/160:ℝ)
              ·
                by_cases h7 : t≤(15/32:ℝ)
                ·
                  by_cases h8 : p≤(1241/320:ℝ)
                  ·
                    exact cyclic_tile_16 (le_of_not_ge h4) h8 (le_of_not_ge h5) h7
                  ·
                    exact cyclic_tile_15 (le_of_not_ge h8) h6 (le_of_not_ge h5) h7
                ·
                  by_cases h8 : p≤(1241/320:ℝ)
                  ·
                    by_cases h9 : t≤(31/64:ℝ)
                    ·
                      exact cyclic_tile_14 (le_of_not_ge h4) h8 (le_of_not_ge h7) h9
                    ·
                      by_cases h10 : p≤(2469/640:ℝ)
                      ·
                        exact cyclic_tile_13 (le_of_not_ge h4) h10 (le_of_not_ge h9) htH
                      ·
                        exact cyclic_tile_12 (le_of_not_ge h10) h8 (le_of_not_ge h9) htH
                  ·
                    by_cases h9 : t≤(31/64:ℝ)
                    ·
                      exact cyclic_tile_11 (le_of_not_ge h8) h6 (le_of_not_ge h7) h9
                    ·
                      by_cases h10 : p≤(499/128:ℝ)
                      ·
                        exact cyclic_tile_10 (le_of_not_ge h8) h10 (le_of_not_ge h9) htH
                      ·
                        exact cyclic_tile_9 (le_of_not_ge h10) h6 (le_of_not_ge h9) htH
              ·
                by_cases h7 : t≤(15/32:ℝ)
                ·
                  by_cases h8 : p≤(1267/320:ℝ)
                  ·
                    exact cyclic_tile_8 (le_of_not_ge h6) h8 (le_of_not_ge h5) h7
                  ·
                    exact cyclic_tile_7 (le_of_not_ge h8) hp4 (le_of_not_ge h5) h7
                ·
                  by_cases h8 : p≤(1267/320:ℝ)
                  ·
                    by_cases h9 : t≤(31/64:ℝ)
                    ·
                      exact cyclic_tile_6 (le_of_not_ge h6) h8 (le_of_not_ge h7) h9
                    ·
                      by_cases h10 : p≤(2521/640:ℝ)
                      ·
                        exact cyclic_tile_5 (le_of_not_ge h6) h10 (le_of_not_ge h9) htH
                      ·
                        exact cyclic_tile_4 (le_of_not_ge h10) h8 (le_of_not_ge h9) htH
                  ·
                    by_cases h9 : t≤(31/64:ℝ)
                    ·
                      exact cyclic_tile_3 (le_of_not_ge h8) hp4 (le_of_not_ge h7) h9
                    ·
                      by_cases h10 : p≤(2547/640:ℝ)
                      ·
                        exact cyclic_tile_2 (le_of_not_ge h8) h10 (le_of_not_ge h9) htH
                      ·
                        by_cases h11 : t≤(63/128:ℝ)
                        ·
                          exact cyclic_tile_1 (le_of_not_ge h10) hp4 (le_of_not_ge h9) h11
                        ·
                          exact cyclic_tile_0 (le_of_not_ge h10) hp4 (le_of_not_ge h11) htH

theorem cyclic_slice_full {p t : ℝ} (hp : (27/10:ℝ)≤p) (hp4 : p≤4)
    (ht : 0≤t) (ht2 : t≤2) :
    3*cyclicConstant p*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
      3*(2*cyclicConstant p-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t| := by
  by_cases h : t≤1/2
  · exact cyclic_slice_small hp hp4 ht h
  · exact cyclic_slice_from_half (by linarith only [hp]) ⟨le_of_not_ge h,ht2⟩


end HlawkaSchatten.Threshold

open scoped BigOperators

namespace HlawkaSchatten.Threshold

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false

theorem threshold_at_least_two_point_seven :
    (27/10:ℝ)≤Real.log 3/Real.log (3/2) := by
  have hlog : 0<Real.log (3/2) := Real.log_pos (by norm_num)
  have hb : ((3/2:ℝ)^27)≤(3:ℝ)^10 := by norm_num
  have H := Real.strictMonoOn_log.monotoneOn
    (show (3/2:ℝ)^27∈Set.Ioi 0 by norm_num)
    (show (3:ℝ)^10∈Set.Ioi 0 by norm_num) hb
  rw [Real.log_pow, Real.log_pow] at H
  exact (le_div_iff₀ hlog).mpr (by linarith only [H])

/-- The remaining light regime needs scalar budgets only on the normalized weight domain. -/
theorem light_through_398_of_scalar_budgets
    (hbudget : ∀ p : ℝ, Real.log 3/Real.log (3/2)≤p → p≤(199/50:ℝ) →
      ∀ w : Fin 4 → ℝ,
        (∀ i, 0≤w i) → (∑ i,w i)=1 → w 0<1/2 →
        (∀ i, i≠0 → w i≤(2*cyclicConstant p-1)^(1-p/(p-1))*w 0) →
        ScalarBudget (p/(p-1)) w
          (w 0*(1/cyclicConstant p)^(p/(p-1))+
            (1-w 0)*(2-1/cyclicConstant p)^(p/(p-1)))) :
    ∀ p : ℝ, Real.log 3/Real.log (3/2)≤p → p≤(199/50:ℝ) →
      ∀ x y z : Fin 3 → ℝ,
        lpNorm p x+lpNorm p y+lpNorm p z=1 →
        lpNorm p x≤lpNorm p (x+y+z) →
        lpNorm p y≤lpNorm p (x+y+z) →
        lpNorm p z≤lpNorm p (x+y+z) →
        lpNorm p (x+y+z)<(2*cyclicConstant p-1)^(1-p/(p-1)) →
        0≤hlawkaDeficit p (cyclicConstant p) x y z := by
  intro p hpW hp4 x y z hS hx hy hz hlight
  have hpL := threshold_at_least_two_point_seven.trans hpW
  have hp : 1<p := by linarith only [hpL]
  let K := cyclicConstant p
  let q := p/(p-1)
  have hK : 1≤K := one_le_cyclicConstant hp
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  let f : Fin 4 → Fin 3 → ℝ := ![-(x+y+z),x,y,z]
  have f0 : f 0=-(x+y+z) := rfl
  have f1 : f 1=x := rfl
  have f2 : f 2=y := rfl
  have f3 : f 3=z := rfl
  have hsum (j : Fin 3) : f 0 j+f 1 j+f 2 j+f 3 j=0 := by
    rw [f0,f1,f2,f3]
    simp only [Pi.neg_apply,Pi.add_apply]
    ring
  have hrows : lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3)=1 := hS
  have hnormMax (i : Fin 4) (hi : i≠0) : lpNorm p (f i)≤lpNorm p (f 0) := by
    fin_cases i
    · exact (hi rfl).elim
    · change lpNorm p x≤lpNorm p (-(x+y+z))
      simpa only [lpNorm_neg] using hx
    · change lpNorm p y≤lpNorm p (-(x+y+z))
      simpa only [lpNorm_neg] using hy
    · change lpNorm p z≤lpNorm p (-(x+y+z))
      simpa only [lpNorm_neg] using hz
  have htotal : lpNorm p (f 0)<(2*K-1)^(1-q)*
      (lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3)) := by
    simpa only [f0,lpNorm_neg,hrows,mul_one] using hlight
  have hweighted : 0<weightedRows p K f := by
    unfold weightedRows
    rw [Fin.sum_univ_four]
    simp only [sharpWeightFactor,ite_true,if_pos rfl,if_neg (by decide : (1:Fin 4)≠0),
      if_neg (by decide : (2:Fin 4)≠0),if_neg (by decide : (3:Fin 4)≠0),one_mul]
    have H := congrArg (fun u : ℝ => (2*K-1)*u) hrows
    nlinarith only [hK,lpNorm_nonneg p (f 0),H]
  let w := transformedWeights p q K f
  obtain ⟨hw0,hwᵢ⟩ := transformedWeights_light_domain (q:=q) hK f hweighted
    (by rw [hrows]; norm_num) hnormMax htotal
  obtain ⟨hw,hs⟩ := transformedWeights_probability (q:=q) hK f hweighted
  have H := hbudget p hpW hp4 w hw hs hw0 hwᵢ
  change ScalarBudget q w (w 0*(1/K)^q+(1-w 0)*(2-1/K)^q) at H
  rw [← transformed_budget_cap (q:=q) hK f hweighted] at H
  have h := sharp_pairs_of_transformed_budget hpq hK f hsum hweighted H
  have hP1 : f 0+f 1=-(y+z) := by rw [f0,f1]; abel
  have hP2 : f 0+f 2=-(x+z) := by rw [f0,f2]; abel
  have hP3 : f 0+f 3=-(x+y) := by rw [f0,f3]; abel
  rw [hP1,hP2,hP3] at h
  simp only [lpNorm_neg,weightedRows,Fin.sum_univ_four,sharpWeightFactor,ite_true,
    if_pos (show (0:Fin 4)=0 from rfl),if_neg (by decide : (1:Fin 4)≠0),
    if_neg (by decide : (2:Fin 4)≠0),if_neg (by decide : (3:Fin 4)≠0),one_mul,f0,f1,f2,f3] at h
  rw [HlawkaSchatten.DiagonalConstruction.hlawkaDeficit_eq]
  simp only [tripleGap,pairGapSum,pairGap]
  change 0≤K*((lpNorm p x+lpNorm p y-lpNorm p (x+y))+
    (lpNorm p x+lpNorm p z-lpNorm p (x+z))+(lpNorm p y+lpNorm p z-lpNorm p (y+z)))-
      (lpNorm p x+lpNorm p y+lpNorm p z-lpNorm p (x+y+z))
  nlinarith only [h]


end HlawkaSchatten.Threshold

open scoped BigOperators

namespace HlawkaSchatten.Threshold

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false

private theorem symmetric_cap_formula {p q K r s : ℝ} (hpq : p.HolderConjugate q)
    (hK : 1≤K) (hs : r+3*s=1) :
    (r+3*s*(2*K-1)^q)/K^q=r*(1/K)^q+(1-r)*(2-1/K)^q := by
  have hK' : 0<K := zero_lt_one.trans_le hK
  have hqK := (Real.rpow_pos_of_pos hK' q).ne'
  have hμ : 0≤2*K-1 := by linarith only [hK]
  have h2 : 2-1/K=(2*K-1)/K := by field_simp
  rw [h2,Real.div_rpow zero_le_one hK'.le,Real.one_rpow,Real.div_rpow hμ hK'.le]
  field_simp [hqK]
  nlinarith only [congrArg (fun t : ℝ => t*(2*K-1)^q) hs]

private theorem symmetric_light_budget {p q K : ℝ}
    (hpq : p.HolderConjugate q) (hK : 1≤K) (hp : (27/10:ℝ)≤p) (hp4 : p≤4)
    (hSlice : ∀ t : ℝ, 0≤t → t≤2 →
      3*K*lpNorm p (![1-t,1-t,2] : Fin 3 → ℝ) ≤
        3*(2*K-1)*lpNorm p (![-t,1,1] : Fin 3 → ℝ)+(3:ℝ)^(1/p)*|2-t|)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0≤w i) (hsum : (∑ i,w i)=1)
    (hhalf : w 0<1/2)
    (hdom : ∀ i, i≠0 → w i≤(2*K-1)^(1-q)*w 0)
    (hsym : w 1=w 2 ∧ w 2=w 3) :
    ScalarBudget q w (w 0*(1/K)^q+(1-w 0)*(2-1/K)^q) := by
  let r := w 0
  let s := w 1
  have hform : r+3*s=1 := by
    simp only [Fin.sum_univ_four,← hsym.2,← hsym.1] at hsum
    change w 0+3*w 1=1
    linarith only [hsum]
  have hratio : (2*K-1)^(1-q)≤1 := by
    have H := Real.rpow_le_rpow_of_exponent_le
      (by linarith only [hK] : 1≤2*K-1) (by linarith [hpq.symm.lt] : 1-q≤0)
    rwa [Real.rpow_zero] at H
  have hsmax : s≤r := (hdom 1 (by decide)).trans ((mul_le_mul_of_nonneg_right hratio (hw 0)).trans_eq (one_mul _))
  have hr : 1/4≤r := by linarith only [hform,hsmax]
  have hs : 0<s := by
    change r<1/2 at hhalf
    linarith only [hform,hhalf]
  have hwEq : w=symmetricWeight r s := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact hsym.1.symm
    · exact (hsym.1.trans hsym.2).symm
  have H := symmetric_sharp_budget_of_slice hpq hp hp4 hK hr hhalf.le hs hform hSlice
  rw [symmetric_cap_formula hpq hK hform,← hwEq] at H
  exact H

theorem light_through_398_of_unequal_budgets
    (hbudget : ∀ p : ℝ, Real.log 3/Real.log (3/2)≤p → p≤(199/50:ℝ) →
      ∀ w : Fin 4 → ℝ,
        (∀ i, 0≤w i) → (∑ i,w i)=1 → w 0<1/2 →
        (∀ i, i≠0 → w i≤(2*cyclicConstant p-1)^(1-p/(p-1))*w 0) →
        ¬(w 1=w 2 ∧ w 2=w 3) →
        ScalarBudget (p/(p-1)) w
          (w 0*(1/cyclicConstant p)^(p/(p-1))+
            (1-w 0)*(2-1/cyclicConstant p)^(p/(p-1)))) :
    ∀ p : ℝ, Real.log 3/Real.log (3/2)≤p → p≤(199/50:ℝ) →
      ∀ x y z : Fin 3 → ℝ,
        lpNorm p x+lpNorm p y+lpNorm p z=1 →
        lpNorm p x≤lpNorm p (x+y+z) →
        lpNorm p y≤lpNorm p (x+y+z) →
        lpNorm p z≤lpNorm p (x+y+z) →
        lpNorm p (x+y+z)<(2*cyclicConstant p-1)^(1-p/(p-1)) →
        0≤hlawkaDeficit p (cyclicConstant p) x y z := by
  apply light_through_398_of_scalar_budgets
  intro p hpW hp4 w hw hsum hhalf hdom
  by_cases hsym : w 1=w 2 ∧ w 2=w 3
  · have hpL := threshold_at_least_two_point_seven.trans hpW
    have hp : 1<p := by linarith only [hpL]
    exact symmetric_light_budget (Real.HolderConjugate.conjExponent hp)
      (one_le_cyclicConstant hp) hpL (hp4.trans (by norm_num))
      (fun _ => cyclic_slice_full hpL (hp4.trans (by norm_num))) w hw hsum hhalf hdom hsym
  · exact hbudget p hpW hp4 w hw hsum hhalf hdom hsym


end HlawkaSchatten.Threshold


namespace HlawkaSchatten.Threshold

theorem light_half_shell_budget {q : ℝ} (hq : 1≤q) {w : Fin 4 → ℝ}
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hhalf : w 0≤1/2) :
    ScalarBudget q w (2*(1-w 0)) := by
  let s := 1-w 0
  let c := 2*s
  let v : Fin 4 → ℝ := Fin.cons (1/2) (fun i : Fin 3 => w i.succ/c)
  have hs : 0<s := by dsimp [s]; linarith only [hhalf]
  have hc : 0<c := mul_pos (by norm_num) hs
  have hv (i : Fin 4) : 0≤v i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change (0:ℝ)≤1/2
      norm_num
    · exact div_nonneg (hw j.succ) hc.le
  have hRest : (∑ i : Fin 3,w i.succ)=s := by
    rw [Fin.sum_univ_succ] at hW
    dsimp [s]
    linarith only [hW]
  have hvSum : ∑ i,v i=1 := by
    rw [Fin.sum_univ_succ]
    simp only [v,Fin.cons_zero,Fin.cons_succ,←Finset.sum_div,hRest]
    have h : s/c=1/2 := by
      apply (div_eq_iff hc.ne').mpr
      dsimp [c]
      ring
    rw [h]
    norm_num
  obtain ⟨a,ha,hacap,hRay⟩ := half_weight_budget hq hv hvSum (show v 0=1/2 from rfl)
  refine ⟨fun j => c*a j,fun j => mul_nonneg hc.le (ha j),?_,?_⟩
  · rw [←Finset.mul_sum]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hacap hc.le
  · intro x
    obtain ⟨h,H⟩ := hRay x
    refine ⟨h,?_⟩
    let F := fun i => moment q ((signCenters (x 0) (x 1) (x 2) i-h)/2)
    have w_le (i : Fin 4) : w i≤c*v i := by
      refine Fin.cases ?_ (fun j => ?_) i
      · change w 0≤c*(1/2)
        dsimp [c,s]
        linarith only [hhalf]
      · change w j.succ≤c*(w j.succ/c)
        rw [mul_comm c,div_mul_cancel₀ _ hc.ne']
    calc
      (∑ i,w i*F i) ≤ ∑ i,(c*v i)*F i := by
        exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (w_le i)
          (Real.rpow_nonneg (abs_nonneg _) _))
      _ = c*(∑ i,v i*F i) := by simp only [Finset.mul_sum,mul_assoc]
      _ ≤ c*(∑ j,a j*moment q (x j)) := mul_le_mul_of_nonneg_left H hc.le
      _ = _ := by simp only [Finset.mul_sum,mul_assoc]

end HlawkaSchatten.Threshold
theorem solution :
    ∀ p : ℝ, Real.log 3 / Real.log (3/2) ≤ p → p ≤ (199/50:ℝ) →
      ∀ x y z : Fin 3 → ℝ,
        lpNorm p x + lpNorm p y + lpNorm p z = 1 →
        lpNorm p x ≤ lpNorm p (x+y+z) →
        lpNorm p y ≤ lpNorm p (x+y+z) →
        lpNorm p z ≤ lpNorm p (x+y+z) →
        lpNorm p (x+y+z) < (2*cyclicConstant p-1)^(1-p/(p-1)) →
        0 ≤ hlawkaDeficit p (cyclicConstant p) x y z := by
  apply HlawkaSchatten.Threshold.light_through_398_of_unequal_budgets
  intro p hThreshold hp398 w hw hW hhalf hLight hUnequal
  let q := p/(p-1)
  let K := cyclicConstant p
  let cap := w 0*(1/K)^q+(1-w 0)*(2-1/K)^q
  have hp : 1<p := by
    have hLow := HlawkaSchatten.Threshold.threshold_at_least_two_point_seven.trans hThreshold
    linarith only [hLow]
  have hq : 1≤q := (le_div_iff₀ (sub_pos.mpr hp)).mpr (by linarith)
  have hK : 1≤K := one_le_cyclicConstant hp
  by_cases hNear : 2*(1-w 0)≤cap
  · obtain ⟨a,ha,hSum,hRay⟩ := HlawkaSchatten.Threshold.light_half_shell_budget hq hw hW hhalf.le
    exact ⟨a,ha,hSum.trans hNear,hRay⟩
  have hFactor : (2*K-1)^(1-q)≤1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (sub_nonpos.mpr hq)
  have hAll (i : Fin 4) : w i≤1/2 := by
    by_cases h : i=0
    · simpa [h] using hhalf.le
    have H := mul_le_mul_of_nonneg_right hFactor (hw 0)
    exact ((hLight i h).trans (by simpa only [one_mul] using H)).trans hhalf.le
  by_cases hSmall : ∃ i,1+2*w i≤cap
  · obtain ⟨i,hi⟩ := hSmall
    obtain ⟨a,ha,hSum,hRay⟩ := HlawkaSchatten.DiagonalCutoff4.scalar_budget_zero_weight_two_bound q hq w hw hAll hW i
    exact ⟨a,ha,hSum.trans hi,hRay⟩
  exact HlawkaSchatten.DiagonalCutoff4.sharp_light_scalar_budget_through_398 p hThreshold hp398 w hw hW hhalf hLight hUnequal (lt_of_not_ge hNear)
    (fun i => lt_of_not_ge (fun hi => hSmall ⟨i,hi⟩))

#print axioms solution
