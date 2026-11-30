-- Prove2me | solution 1 for Hlawka398.slabs
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T15:30:44.103639+00:00
-- url     : https://prove2.me/submissions/58b5728d-f995-4273-abbc-2670c4aa3498

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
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

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4

theorem cyclicA_eq_norm {p t : ℝ} (ht : 0 ≤ t) :
    cyclicA p t = lpNorm p ![t,1,1] := by
  simp only [cyclicA,lpNorm,Fin.sum_univ_three]
  congr 1
  change t^p+2=‖t‖^p+‖(1:ℝ)‖^p+‖(1:ℝ)‖^p
  simp [Real.norm_eq_abs,abs_of_nonneg ht]
  ring

theorem cyclicB_eq_norm (p t : ℝ) :
    cyclicB p t = lpNorm p ![2,1-t,1-t] := by
  simp only [cyclicB,lpNorm,Fin.sum_univ_three]
  congr 1
  change 2*|1-t|^p+2^p=‖(2:ℝ)‖^p+‖1-t‖^p+‖1-t‖^p
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

/-- A witness bound retaining the small positive tails in the pair norm. -/
theorem cyclicConstant_lower_from_bounds {p k t AU CU BL : ℝ}
    (hp : 1 < p) (ht : t ∈ Set.Icc (1/2 : ℝ) 2) (hk : 1/2 ≤ k)
    (hA : cyclicA p t ≤ AU) (hC : (3 : ℝ)^(1/p) ≤ CU) (hB : BL ≤ cyclicB p t)
    (hmargin : (6*k-3)*AU+CU*(2-t) < 3*k*BL) :
    k < cyclicConstant p := by
  have hden := cyclic_denominator_pos hp (show 0 ≤ t by linarith [ht.1])
  have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 6*k-3 by linarith)
  have h2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2-t by linarith [ht.2])
  have h3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 3*k by linarith)
  have hratio : k < cyclicRatio p t := by
    rw [cyclicRatio,abs_of_nonneg (show 0 ≤ 2-t by linarith [ht.2]),lt_div_iff₀ hden]
    nlinarith only [h1,h2,h3,hmargin]
  exact hratio.trans_le (cyclicRatio_le_constant hp ht)

/-- An affine supporting line for the singleton norm and a uniform pair cap
give a one-dimensional interval bound for the cyclic quotient. -/
theorem cyclicRatio_upper_from_affine {p t K alpha beta CL BU : ℝ}
    (hp : 1 < p) (ht : t ∈ Set.Icc (1/2 : ℝ) 2) (hK : 1/2 ≤ K)
    (hA : alpha*t+beta ≤ cyclicA p t) (hC : CL ≤ (3 : ℝ)^(1/p))
    (hB : cyclicB p t ≤ BU)
    (hmargin : 3*K*BU ≤ (6*K-3)*(alpha*t+beta)+CL*(2-t)) :
    cyclicRatio p t ≤ K := by
  have hden := cyclic_denominator_pos hp (show 0 ≤ t by linarith [ht.1])
  have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 6*K-3 by linarith)
  have h2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2-t by linarith [ht.2])
  have h3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 3*K by linarith)
  rw [cyclicRatio,abs_of_nonneg (show 0 ≤ 2-t by linarith [ht.2]),div_le_iff₀ hden]
  nlinarith only [h1,h2,h3,hmargin]

theorem cyclicConstant_upper_of_ratios {p K : ℝ} (hp : 1 < p)
    (h : ∀ t ∈ Set.Icc (1/2 : ℝ) 2, cyclicRatio p t ≤ K) :
    cyclicConstant p ≤ K := by
  obtain ⟨t,ht,he⟩ := cyclic_maximum_attained hp
  rw [← he]
  exact h t ht

theorem cyclicA_cap_from_power {p a t C : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hap : a ≤ p)
    (ht : 0 ≤ t) (htC : t ≤ C) (hC : 1 ≤ C)
    (hbudget : t^a+2 ≤ C^a) : cyclicA p t ≤ C := by
  rw [cyclicA_eq_norm ht]
  apply norm_cap_power_sum hp ha hap (by linarith)
  · intro i; fin_cases i <;> simp [abs_of_nonneg ht] <;> linarith
  · simp [Fin.sum_univ_three,abs_of_nonneg ht]
    nlinarith only [hbudget]

theorem cyclicB_cap_from_power {p a t H C : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hap : a ≤ p)
    (hH : 0 ≤ H) (hHC : H ≤ C) (hC : 2 ≤ C) (ht : |1-t| ≤ H)
    (hbudget : (2 : ℝ)^a+2*H^a ≤ C^a) : cyclicB p t ≤ C := by
  rw [cyclicB_eq_norm]
  apply norm_cap_power_sum hp ha hap (by linarith)
  · intro i; fin_cases i <;> simp <;> linarith
  · have htail := Real.rpow_le_rpow (abs_nonneg (1-t)) ht ha
    simp [Fin.sum_univ_three]
    nlinarith only [htail,hbudget]

end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
def permutation3 : Fin 6 → Equiv.Perm (Fin 3) := ![
  Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1,
  (Equiv.swap 1 2).trans (Equiv.swap 0 1),
  (Equiv.swap 0 1).trans (Equiv.swap 1 2), Equiv.swap 0 2]

end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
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

end HlawkaSchatten.DiagonalCutoff4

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

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option Elab.async false

namespace HlawkaSchatten.DiagonalCutoff4
private theorem windowEnvelopeRoot_mono {p b : ℝ} (hp : 0 < p) (hpb : p ≤ b)
    {q : ℝ} (hq : 0 ≤ q) : scalarEnvelopeRoot p q ≤ scalarEnvelopeRoot b q := by
  have hb : 0 < b := hp.trans_le hpb
  have hj := (Real.concaveOn_rpow (p := p/b) (by positivity) ((div_le_one hb).2 hpb)).2
    (show (1:ℝ) ∈ Set.Ici 0 by norm_num)
    (show q^(b:ℝ) ∈ Set.Ici 0 from Real.rpow_nonneg hq _)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)+1/2=1)
  simp only [smul_eq_mul,mul_one,Real.one_rpow,← Real.rpow_mul hq] at hj
  have he : (b:ℝ)*(p/b)=p := by field_simp
  rw [he] at hj
  have hj' : (1+q^p)/2 ≤ ((1+q^(b:ℝ))/2)^(p/b) := by
    rw [show (1+q^p)/2 = (1/2:ℝ)+1/2*q^p by ring,
      show (1+q^(b:ℝ))/2 = (1/2:ℝ)+1/2*q^(b:ℝ) by ring]
    exact hj
  unfold scalarEnvelopeRoot
  have hh := Real.rpow_le_rpow (show 0 ≤ (1+q^p)/2 by positivity) hj' (one_div_nonneg.mpr hp.le)
  rw [← Real.rpow_mul (show 0 ≤ (1+q^(b:ℝ))/2 by positivity)] at hh
  have ht : (p/b)*(1/p)=1/b := by field_simp
  rwa [ht] at hh


private theorem lp_mono_coordinatewise (p : ℝ) (hp : 0 ≤ p)
    (x y : Fin 3 → ℝ) (h : ∀ i, ‖x i‖ ≤ ‖y i‖) : lpNorm p x ≤ lpNorm p y := by
  unfold lpNorm
  exact Real.rpow_le_rpow (by positivity)
    (Finset.sum_le_sum (fun i _ => Real.rpow_le_rpow (norm_nonneg _) (h i) hp)) (by positivity)

end HlawkaSchatten.DiagonalCutoff4



namespace HlawkaSchatten.DiagonalCutoff4

private theorem wide_window_slab_bounds_0 (p : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (797/200 : ℝ)) :
    (36479/25000 : ℝ) < cyclicConstant p ∧ scalarEnvelope p (622079/1000000 : ℝ) < (36479/25000 : ℝ) ∧
      (758787/1000000 : ℝ)*(3:ℝ)^(1/p) ≤ 1 := by
  have hpa : 1 < p := by linarith only [ha]
  have hpos : 0 < p := by linarith only [ha]
  have hcu : (3:ℝ)^(50/199 : ℝ) ≤ (2635783335711/2000000000000 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(2635783335711/2000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨2635783335711, 2000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hcmono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by norm_num : 0 < (199/50 : ℝ)) ha)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hcmono
  have hc : (3:ℝ)^(1/p) ≤ (2635783335711/2000000000000 : ℝ) := hcmono.trans hcu
  have hna : lpNorm (199/50 : ℝ) ![(2999/4000 : ℝ),1,1] ≤ (1235173879313/1000000000000 : ℝ) := by
    have h0 : (2999/4000 : ℝ)^(199/50 : ℝ) ≤ (3178100072647/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2999/4000:ℚ)) (y:=(3178100072647/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨2999, 2000, -1⟩ ⟨3178100072647, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (23178100072649/10000000000000 : ℝ)^(50/199 : ℝ) ≤ (1235173879313/1000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(23178100072649/10000000000000:ℚ)) (y:=(1235173879313/1000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨23178100072649, 20000000000000, 1⟩ ⟨1235173879313, 1000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2999/4000 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnb : (20002537848059/10000000000000 : ℝ) ≤ lpNorm (797/200 : ℝ) ![2,(1001/4000 : ℝ),(1001/4000 : ℝ)] := by
    have h0 : (2 : ℝ)^(797/200 : ℝ) ≥ (158345065026433/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2:ℚ)) (y:=(158345065026433/10000000000000:ℚ)) (p:=(797/200:ℚ)) ⟨1, 1, 1⟩ ⟨158345065026433, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1001/4000 : ℝ)^(797/200 : ℝ) ≥ (40042458423/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1001/4000:ℚ)) (y:=(40042458423/10000000000000:ℚ)) (p:=(797/200:ℚ)) ⟨1001, 1000, -2⟩ ⟨40042458423, 39062500000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (1001/4000 : ℝ)^(797/200 : ℝ) ≥ (40042458423/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1001/4000:ℚ)) (y:=(40042458423/10000000000000:ℚ)) (p:=(797/200:ℚ)) ⟨1001, 1000, -2⟩ ⟨40042458423, 39062500000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (158425149943279/10000000000000 : ℝ)^(200/797 : ℝ) ≥ (20002537848059/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(158425149943279/10000000000000:ℚ)) (y:=(20002537848059/10000000000000:ℚ)) (p:=(200/797:ℚ)) ⟨158425149943279, 80000000000000, 3⟩ ⟨20002537848059, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(797/200 : ℝ) = (200/797 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1001/4000 : ℝ))]
    linarith only [h0,h1,h2]
  have hA : cyclicA p (2999/4000 : ℝ) ≤ (1235173879313/1000000000000 : ℝ) := by
    rw [cyclicA_eq_norm (p := p) (t := (2999/4000 : ℝ)) (by norm_num)]
    exact (lpNorm_antitone_exponent_three (by norm_num) ha _).trans hna
  have hB : (20002537848059/10000000000000 : ℝ) ≤ cyclicB p (2999/4000 : ℝ) := by
    rw [cyclicB_eq_norm]
    apply le_trans hnb
    have harg : ![(2:ℝ),(1001/4000 : ℝ),(1001/4000 : ℝ)] = ![2,1-(2999/4000 : ℝ),1-(2999/4000 : ℝ)] := by
      ext j; fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
        Matrix.head_cons,Matrix.tail_cons]
    rw [← harg]
    exact lpNorm_antitone_exponent_three hpa.le hb _
  have hK := cyclicConstant_lower_from_bounds hpa
    (show (2999/4000 : ℝ) ∈ Set.Icc (1/2:ℝ) 2 by norm_num) (by norm_num : (1/2:ℝ) ≤ (36479/25000 : ℝ))
    hA hc hB (by norm_num)
  have hd := mul_le_mul_of_nonneg_left hc (by norm_num : 0 ≤ (758787/1000000 : ℝ))
  have hqpower : (622079/1000000 : ℝ)^(797/200 : ℝ) ≤ (1508253979943/10000000000000 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(622079/1000000:ℚ)) (y:=(1508253979943/10000000000000:ℚ)) (p:=(797/200:ℚ)) ⟨622079, 500000, -1⟩ ⟨1508253979943, 1250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hqroot : (11508253979943/20000000000000 : ℝ)^(200/797 : ℝ) ≤ (870500438647/1000000000000 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(11508253979943/20000000000000:ℚ)) (y:=(870500438647/1000000000000:ℚ)) (p:=(200/797:ℚ)) ⟨11508253979943, 10000000000000, -1⟩ ⟨870500438647, 500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hq : scalarEnvelopeRoot (797/200 : ℝ) (622079/1000000 : ℝ) ≤ (870500438647/1000000000000 : ℝ) := by
    unfold scalarEnvelopeRoot
    rw [show (1:ℝ)/(797/200 : ℝ) = (200/797 : ℝ) by norm_num]
    apply le_trans _ hqroot
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    linarith only [hqpower]
  have hpq := (windowEnvelopeRoot_mono hpos hb (by norm_num : 0 ≤ (622079/1000000 : ℝ))).trans hq
  have hdenom : 0 < 2*(1-scalarEnvelopeRoot p (622079/1000000 : ℝ)) := by linarith only [hpq]
  refine ⟨hK, ?_, ?_⟩
  · unfold scalarEnvelope
    exact (div_lt_iff₀ hdenom).mpr (by linarith only [hpq])
  · linarith only [hd]

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private theorem wide_window_slab_bounds_1 (p : ℝ) (ha : (797/200 : ℝ) ≤ p) (hb : p ≤ (399/100 : ℝ)) :
    (73057/50000 : ℝ) < cyclicConstant p ∧ scalarEnvelope p (310751/500000 : ℝ) < (73057/50000 : ℝ) ∧
      (15181/20000 : ℝ)*(3:ℝ)^(1/p) ≤ 1 := by
  have hpa : 1 < p := by linarith only [ha]
  have hpos : 0 < p := by linarith only [ha]
  have hcu : (3:ℝ)^(200/797 : ℝ) ≤ (2634870615721/2000000000000 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(2634870615721/2000000000000:ℚ)) (p:=(200/797:ℚ)) ⟨3, 2, 1⟩ ⟨2634870615721, 2000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hcmono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by norm_num : 0 < (797/200 : ℝ)) ha)
  rw [show (1:ℝ)/(797/200 : ℝ) = (200/797 : ℝ) by norm_num] at hcmono
  have hc : (3:ℝ)^(1/p) ≤ (2634870615721/2000000000000 : ℝ) := hcmono.trans hcu
  have hna : lpNorm (797/200 : ℝ) ![(74953/100000 : ℝ),1,1] ≤ (12347358432901/10000000000000 : ℝ) := by
    have h0 : (74953/100000 : ℝ)^(797/200 : ℝ) ≤ (3169817403477/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(74953/100000:ℚ)) (y:=(3169817403477/10000000000000:ℚ)) (p:=(797/200:ℚ)) ⟨74953, 50000, -1⟩ ⟨3169817403477, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(797/200 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(797/200 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (23169817403479/10000000000000 : ℝ)^(200/797 : ℝ) ≤ (12347358432901/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(23169817403479/10000000000000:ℚ)) (y:=(12347358432901/10000000000000:ℚ)) (p:=(200/797:ℚ)) ⟨23169817403479, 20000000000000, 1⟩ ⟨12347358432901, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(797/200 : ℝ) = (200/797 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (74953/100000 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnb : (4000503455391/2000000000000 : ℝ) ≤ lpNorm (399/100 : ℝ) ![2,(25047/100000 : ℝ),(25047/100000 : ℝ)] := by
    have h0 : (2 : ℝ)^(399/100 : ℝ) ≥ (6355791970797/400000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2:ℚ)) (y:=(6355791970797/400000000000:ℚ)) (p:=(399/100:ℚ)) ⟨1, 1, 1⟩ ⟨6355791970797, 3200000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (25047/100000 : ℝ)^(399/100 : ℝ) ≥ (39905734237/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(25047/100000:ℚ)) (y:=(39905734237/10000000000000:ℚ)) (p:=(399/100:ℚ)) ⟨25047, 25000, -2⟩ ⟨39905734237, 39062500000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (25047/100000 : ℝ)^(399/100 : ℝ) ≥ (39905734237/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(25047/100000:ℚ)) (y:=(39905734237/10000000000000:ℚ)) (p:=(399/100:ℚ)) ⟨25047, 25000, -2⟩ ⟨39905734237, 39062500000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (158974610738399/10000000000000 : ℝ)^(100/399 : ℝ) ≥ (4000503455391/2000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(158974610738399/10000000000000:ℚ)) (y:=(4000503455391/2000000000000:ℚ)) (p:=(100/399:ℚ)) ⟨158974610738399, 80000000000000, 3⟩ ⟨4000503455391, 4000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(399/100 : ℝ) = (100/399 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (25047/100000 : ℝ))]
    linarith only [h0,h1,h2]
  have hA : cyclicA p (74953/100000 : ℝ) ≤ (12347358432901/10000000000000 : ℝ) := by
    rw [cyclicA_eq_norm (p := p) (t := (74953/100000 : ℝ)) (by norm_num)]
    exact (lpNorm_antitone_exponent_three (by norm_num) ha _).trans hna
  have hB : (4000503455391/2000000000000 : ℝ) ≤ cyclicB p (74953/100000 : ℝ) := by
    rw [cyclicB_eq_norm]
    apply le_trans hnb
    have harg : ![(2:ℝ),(25047/100000 : ℝ),(25047/100000 : ℝ)] = ![2,1-(74953/100000 : ℝ),1-(74953/100000 : ℝ)] := by
      ext j; fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
        Matrix.head_cons,Matrix.tail_cons]
    rw [← harg]
    exact lpNorm_antitone_exponent_three hpa.le hb _
  have hK := cyclicConstant_lower_from_bounds hpa
    (show (74953/100000 : ℝ) ∈ Set.Icc (1/2:ℝ) 2 by norm_num) (by norm_num : (1/2:ℝ) ≤ (73057/50000 : ℝ))
    hA hc hB (by norm_num)
  have hd := mul_le_mul_of_nonneg_left hc (by norm_num : 0 ≤ (15181/20000 : ℝ))
  have hqpower : (310751/500000 : ℝ)^(399/100 : ℝ) ≤ (1499117579143/10000000000000 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(310751/500000:ℚ)) (y:=(1499117579143/10000000000000:ℚ)) (p:=(399/100:ℚ)) ⟨310751, 250000, -1⟩ ⟨1499117579143, 1250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hqroot : (11499117579143/20000000000000 : ℝ)^(100/399 : ℝ) ≤ (8704784516873/10000000000000 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(11499117579143/20000000000000:ℚ)) (y:=(8704784516873/10000000000000:ℚ)) (p:=(100/399:ℚ)) ⟨11499117579143, 10000000000000, -1⟩ ⟨8704784516873, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hq : scalarEnvelopeRoot (399/100 : ℝ) (310751/500000 : ℝ) ≤ (8704784516873/10000000000000 : ℝ) := by
    unfold scalarEnvelopeRoot
    rw [show (1:ℝ)/(399/100 : ℝ) = (100/399 : ℝ) by norm_num]
    apply le_trans _ hqroot
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    linarith only [hqpower]
  have hpq := (windowEnvelopeRoot_mono hpos hb (by norm_num : 0 ≤ (310751/500000 : ℝ))).trans hq
  have hdenom : 0 < 2*(1-scalarEnvelopeRoot p (310751/500000 : ℝ)) := by linarith only [hpq]
  refine ⟨hK, ?_, ?_⟩
  · unfold scalarEnvelope
    exact (div_lt_iff₀ hdenom).mpr (by linarith only [hpq])
  · linarith only [hd]

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private theorem wide_window_slab_bounds_2 (p : ℝ) (ha : (399/100 : ℝ) ≤ p) (hb : p ≤ (799/200 : ℝ)) :
    (18289/12500 : ℝ) < cyclicConstant p ∧ scalarEnvelope p (9702/15625 : ℝ) < (18289/12500 : ℝ) ∧
      (47457/62500 : ℝ)*(3:ℝ)^(1/p) ≤ 1 := by
  have hpa : 1 < p := by linarith only [ha]
  have hpos : 0 < p := by linarith only [ha]
  have hcu : (3:ℝ)^(100/399 : ℝ) ≤ (13169802490599/10000000000000 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(13169802490599/10000000000000:ℚ)) (p:=(100/399:ℚ)) ⟨3, 2, 1⟩ ⟨13169802490599, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hcmono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by norm_num : 0 < (399/100 : ℝ)) ha)
  rw [show (1:ℝ)/(399/100 : ℝ) = (100/399 : ℝ) by norm_num] at hcmono
  have hc : (3:ℝ)^(1/p) ≤ (13169802490599/10000000000000 : ℝ) := hcmono.trans hcu
  have hna : lpNorm (399/100 : ℝ) ![(7493/10000 : ℝ),1,1] ≤ (12342969217471/10000000000000 : ℝ) := by
    have h0 : (7493/10000 : ℝ)^(399/100 : ℝ) ≤ (3161377609469/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(7493/10000:ℚ)) (y:=(3161377609469/10000000000000:ℚ)) (p:=(399/100:ℚ)) ⟨7493, 5000, -1⟩ ⟨3161377609469, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(399/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(399/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (23161377609471/10000000000000 : ℝ)^(100/399 : ℝ) ≤ (12342969217471/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(23161377609471/10000000000000:ℚ)) (y:=(12342969217471/10000000000000:ℚ)) (p:=(100/399:ℚ)) ⟨23161377609471, 20000000000000, 1⟩ ⟨12342969217471, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(399/100 : ℝ) = (100/399 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (7493/10000 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnb : (10001248644297/5000000000000 : ℝ) ≤ lpNorm (799/200 : ℝ) ![2,(2507/10000 : ℝ),(2507/10000 : ℝ)] := by
    have h0 : (2 : ℝ)^(799/200 : ℝ) ≥ (79723221026229/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2:ℚ)) (y:=(79723221026229/5000000000000:ℚ)) (p:=(799/200:ℚ)) ⟨1, 1, 1⟩ ⟨79723221026229, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (2507/10000 : ℝ)^(799/200 : ℝ) ≥ (19888020937/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2507/10000:ℚ)) (y:=(19888020937/5000000000000:ℚ)) (p:=(799/200:ℚ)) ⟨2507, 2500, -2⟩ ⟨19888020937, 19531250000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (2507/10000 : ℝ)^(799/200 : ℝ) ≥ (19888020937/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2507/10000:ℚ)) (y:=(19888020937/5000000000000:ℚ)) (p:=(799/200:ℚ)) ⟨2507, 2500, -2⟩ ⟨19888020937, 19531250000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (79762997068103/5000000000000 : ℝ)^(200/799 : ℝ) ≥ (10001248644297/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(79762997068103/5000000000000:ℚ)) (y:=(10001248644297/5000000000000:ℚ)) (p:=(200/799:ℚ)) ⟨79762997068103, 40000000000000, 3⟩ ⟨10001248644297, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(799/200 : ℝ) = (200/799 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (2507/10000 : ℝ))]
    linarith only [h0,h1,h2]
  have hA : cyclicA p (7493/10000 : ℝ) ≤ (12342969217471/10000000000000 : ℝ) := by
    rw [cyclicA_eq_norm (p := p) (t := (7493/10000 : ℝ)) (by norm_num)]
    exact (lpNorm_antitone_exponent_three (by norm_num) ha _).trans hna
  have hB : (10001248644297/5000000000000 : ℝ) ≤ cyclicB p (7493/10000 : ℝ) := by
    rw [cyclicB_eq_norm]
    apply le_trans hnb
    have harg : ![(2:ℝ),(2507/10000 : ℝ),(2507/10000 : ℝ)] = ![2,1-(7493/10000 : ℝ),1-(7493/10000 : ℝ)] := by
      ext j; fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
        Matrix.head_cons,Matrix.tail_cons]
    rw [← harg]
    exact lpNorm_antitone_exponent_three hpa.le hb _
  have hK := cyclicConstant_lower_from_bounds hpa
    (show (7493/10000 : ℝ) ∈ Set.Icc (1/2:ℝ) 2 by norm_num) (by norm_num : (1/2:ℝ) ≤ (18289/12500 : ℝ))
    hA hc hB (by norm_num)
  have hd := mul_le_mul_of_nonneg_left hc (by norm_num : 0 ≤ (47457/62500 : ℝ))
  have hqpower : (9702/15625 : ℝ)^(799/200 : ℝ) ≤ (1490046325667/10000000000000 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(9702/15625:ℚ)) (y:=(1490046325667/10000000000000:ℚ)) (p:=(799/200:ℚ)) ⟨19404, 15625, -1⟩ ⟨1490046325667, 1250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hqroot : (11490046325667/20000000000000 : ℝ)^(200/799 : ℝ) ≤ (870457618167/1000000000000 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(11490046325667/20000000000000:ℚ)) (y:=(870457618167/1000000000000:ℚ)) (p:=(200/799:ℚ)) ⟨11490046325667, 10000000000000, -1⟩ ⟨870457618167, 500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hq : scalarEnvelopeRoot (799/200 : ℝ) (9702/15625 : ℝ) ≤ (870457618167/1000000000000 : ℝ) := by
    unfold scalarEnvelopeRoot
    rw [show (1:ℝ)/(799/200 : ℝ) = (200/799 : ℝ) by norm_num]
    apply le_trans _ hqroot
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    linarith only [hqpower]
  have hpq := (windowEnvelopeRoot_mono hpos hb (by norm_num : 0 ≤ (9702/15625 : ℝ))).trans hq
  have hdenom : 0 < 2*(1-scalarEnvelopeRoot p (9702/15625 : ℝ)) := by linarith only [hpq]
  refine ⟨hK, ?_, ?_⟩
  · unfold scalarEnvelope
    exact (div_lt_iff₀ hdenom).mpr (by linarith only [hpq])
  · linarith only [hd]

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private theorem wide_window_slab_bounds_3 (p : ℝ) (ha : (799/200 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ)) :
    (146511/100000 : ℝ) < cyclicConstant p ∧ scalarEnvelope p (9693/15625 : ℝ) < (146511/100000 : ℝ) ∧
      (379787/500000 : ℝ)*(3:ℝ)^(1/p) ≤ 1 := by
  have hpa : 1 < p := by linarith only [ha]
  have hpos : 0 < p := by linarith only [ha]
  have hcu : (3:ℝ)^(200/799 : ℝ) ≤ (3291316214809/2500000000000 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(3291316214809/2500000000000:ℚ)) (p:=(200/799:ℚ)) ⟨3, 2, 1⟩ ⟨3291316214809, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hcmono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by norm_num : 0 < (799/200 : ℝ)) ha)
  rw [show (1:ℝ)/(799/200 : ℝ) = (200/799 : ℝ) by norm_num] at hcmono
  have hc : (3:ℝ)^(1/p) ≤ (3291316214809/2500000000000 : ℝ) := hcmono.trans hcu
  have hna : lpNorm (799/200 : ℝ) ![(18727/25000 : ℝ),1,1] ≤ (12338616113251/10000000000000 : ℝ) := by
    have h0 : (18727/25000 : ℝ)^(799/200 : ℝ) ≤ (1576558791197/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(18727/25000:ℚ)) (y:=(1576558791197/5000000000000:ℚ)) (p:=(799/200:ℚ)) ⟨18727, 12500, -1⟩ ⟨1576558791197, 1250000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(799/200 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(799/200 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (5788279395599/2500000000000 : ℝ)^(200/799 : ℝ) ≤ (12338616113251/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5788279395599/2500000000000:ℚ)) (y:=(12338616113251/10000000000000:ℚ)) (p:=(200/799:ℚ)) ⟨5788279395599, 5000000000000, 1⟩ ⟨12338616113251, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(799/200 : ℝ) = (200/799 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (18727/25000 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnb : (10001238541189/5000000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![2,(6273/25000 : ℝ),(6273/25000 : ℝ)] := by
    have h0 : (2 : ℝ)^(4 : ℝ) ≥ (16 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (6273/25000 : ℝ)^(4 : ℝ) ≥ (19820340897/5000000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h2 : (6273/25000 : ℝ)^(4 : ℝ) ≥ (19820340897/5000000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have hroot : (40019820340897/2500000000000 : ℝ)^(1/4 : ℝ) ≥ (10001238541189/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(40019820340897/2500000000000:ℚ)) (y:=(10001238541189/5000000000000:ℚ)) (p:=(1/4:ℚ)) ⟨40019820340897, 40000000000000, 4⟩ ⟨10001238541189, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (6273/25000 : ℝ))]
    linarith only [h0,h1,h2]
  have hA : cyclicA p (18727/25000 : ℝ) ≤ (12338616113251/10000000000000 : ℝ) := by
    rw [cyclicA_eq_norm (p := p) (t := (18727/25000 : ℝ)) (by norm_num)]
    exact (lpNorm_antitone_exponent_three (by norm_num) ha _).trans hna
  have hB : (10001238541189/5000000000000 : ℝ) ≤ cyclicB p (18727/25000 : ℝ) := by
    rw [cyclicB_eq_norm]
    apply le_trans hnb
    have harg : ![(2:ℝ),(6273/25000 : ℝ),(6273/25000 : ℝ)] = ![2,1-(18727/25000 : ℝ),1-(18727/25000 : ℝ)] := by
      ext j; fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
        Matrix.head_cons,Matrix.tail_cons]
    rw [← harg]
    exact lpNorm_antitone_exponent_three hpa.le hb _
  have hK := cyclicConstant_lower_from_bounds hpa
    (show (18727/25000 : ℝ) ∈ Set.Icc (1/2:ℝ) 2 by norm_num) (by norm_num : (1/2:ℝ) ≤ (146511/100000 : ℝ))
    hA hc hB (by norm_num)
  have hd := mul_le_mul_of_nonneg_left hc (by norm_num : 0 ≤ (379787/500000 : ℝ))
  have hqpower : (9693/15625 : ℝ)^(4 : ℝ) ≤ (370248029261/2500000000000 : ℝ) := by
    exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
  have hqroot : (2870248029261/5000000000000 : ℝ)^(1/4 : ℝ) ≤ (1740874049319/2000000000000 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2870248029261/5000000000000:ℚ)) (y:=(1740874049319/2000000000000:ℚ)) (p:=(1/4:ℚ)) ⟨2870248029261, 2500000000000, -1⟩ ⟨1740874049319, 1000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hq : scalarEnvelopeRoot (4 : ℝ) (9693/15625 : ℝ) ≤ (1740874049319/2000000000000 : ℝ) := by
    unfold scalarEnvelopeRoot
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans _ hqroot
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    linarith only [hqpower]
  have hpq := (windowEnvelopeRoot_mono hpos hb (by norm_num : 0 ≤ (9693/15625 : ℝ))).trans hq
  have hdenom : 0 < 2*(1-scalarEnvelopeRoot p (9693/15625 : ℝ)) := by linarith only [hpq]
  refine ⟨hK, ?_, ?_⟩
  · unfold scalarEnvelope
    exact (div_lt_iff₀ hdenom).mpr (by linarith only [hpq])
  · linarith only [hd]

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

structure UpperWideSlab where
  lower : ℚ
  upper : ℚ
  k : ℚ
  q : ℚ
  d : ℚ

def upper_wide_slab : Fin 4 → UpperWideSlab := ![⟨(199/50:ℚ),(797/200:ℚ),(36479/25000:ℚ),(622079/1000000:ℚ),(758787/1000000:ℚ)⟩, ⟨(797/200:ℚ),(399/100:ℚ),(73057/50000:ℚ),(310751/500000:ℚ),(15181/20000:ℚ)⟩, ⟨(399/100:ℚ),(799/200:ℚ),(18289/12500:ℚ),(9702/15625:ℚ),(47457/62500:ℚ)⟩, ⟨(799/200:ℚ),(4:ℚ),(146511/100000:ℚ),(9693/15625:ℚ),(379787/500000:ℚ)⟩]

theorem upper_wide_slab_scalar_bounds (i : Fin 4) (p : ℝ)
    (ha : ((upper_wide_slab i).lower:ℝ)≤p) (hb : p≤((upper_wide_slab i).upper:ℝ)) :
    ((upper_wide_slab i).k:ℝ)<cyclicConstant p ∧
      scalarEnvelope p ((upper_wide_slab i).q:ℝ)<(upper_wide_slab i).k ∧
      ((upper_wide_slab i).d:ℝ)*(3:ℝ)^(1/p)≤1 := by
  fin_cases i
  · norm_num [upper_wide_slab,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail,
      Function.comp_apply] at ha hb ⊢
    simpa only [one_div] using wide_window_slab_bounds_0 p ha hb
  · norm_num [upper_wide_slab,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail,
      Function.comp_apply] at ha hb ⊢
    simpa only [one_div] using wide_window_slab_bounds_1 p ha hb
  · norm_num [upper_wide_slab,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail,
      Function.comp_apply] at ha hb ⊢
    simpa only [one_div] using wide_window_slab_bounds_2 p ha hb
  · norm_num [upper_wide_slab,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail,
      Function.comp_apply] at ha hb ⊢
    simpa only [one_div] using wide_window_slab_bounds_3 p ha hb

theorem upper_wide_slab_exists (p : ℝ) (ha : (199/50:ℝ)≤p) (hb : p≤4) :
    ∃ i : Fin 4, ((upper_wide_slab i).lower:ℝ)≤p ∧ p≤(upper_wide_slab i).upper := by
  by_cases h0 : p≤(797/200 : ℝ)
  · exact ⟨0,by simpa [upper_wide_slab,Rat.cast_div] using ha,by simpa [upper_wide_slab,Rat.cast_div] using h0⟩
  by_cases h1 : p≤(399/100 : ℝ)
  · exact ⟨1,by simpa [upper_wide_slab,Rat.cast_div] using (le_of_lt (lt_of_not_ge h0)),by simpa [upper_wide_slab,Rat.cast_div] using h1⟩
  by_cases h2 : p≤(799/200 : ℝ)
  · exact ⟨2,by simpa [upper_wide_slab,Rat.cast_div] using (le_of_lt (lt_of_not_ge h1)),by simpa [upper_wide_slab,Rat.cast_div] using h2⟩
  exact ⟨3,by simpa [upper_wide_slab,Rat.cast_div] using (le_of_lt (lt_of_not_ge h2)),by simpa [upper_wide_slab,Rat.cast_div] using hb⟩


end HlawkaSchatten.DiagonalCutoff4

end


open HlawkaSchatten.DiagonalConstruction

theorem solution (p : ℝ) :
    ((199/50 : ℝ)≤p → p≤(797/200 : ℝ) →
      (36479/25000 : ℝ)<cyclicConstant p ∧ scalarEnvelope p (622079/1000000 : ℝ)<(36479/25000 : ℝ) ∧
      (758787/1000000 : ℝ)*(3:ℝ)^(1/p)≤1) ∧
    ((797/200 : ℝ)≤p → p≤(399/100 : ℝ) →
      (73057/50000 : ℝ)<cyclicConstant p ∧ scalarEnvelope p (310751/500000 : ℝ)<(73057/50000 : ℝ) ∧
      (15181/20000 : ℝ)*(3:ℝ)^(1/p)≤1) ∧
    ((399/100 : ℝ)≤p → p≤(799/200 : ℝ) →
      (18289/12500 : ℝ)<cyclicConstant p ∧ scalarEnvelope p (9702/15625 : ℝ)<(18289/12500 : ℝ) ∧
      (47457/62500 : ℝ)*(3:ℝ)^(1/p)≤1) ∧
    ((799/200 : ℝ)≤p → p≤(4 : ℝ) →
      (146511/100000 : ℝ)<cyclicConstant p ∧ scalarEnvelope p (9693/15625 : ℝ)<(146511/100000 : ℝ) ∧
      (379787/500000 : ℝ)*(3:ℝ)^(1/p)≤1) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro ha hb
    simpa only [one_div] using HlawkaSchatten.DiagonalCutoff4.wide_window_slab_bounds_0 p ha hb
  · intro ha hb
    simpa only [one_div] using HlawkaSchatten.DiagonalCutoff4.wide_window_slab_bounds_1 p ha hb
  · intro ha hb
    simpa only [one_div] using HlawkaSchatten.DiagonalCutoff4.wide_window_slab_bounds_2 p ha hb
  · intro ha hb
    simpa only [one_div] using HlawkaSchatten.DiagonalCutoff4.wide_window_slab_bounds_3 p ha hb
#print axioms solution
