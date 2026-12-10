-- Prove2me | solution 1 for HeilmanPropeller.remark_1_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T05:49:00.732286+00:00
-- url     : https://prove2.me/submissions/3f94dafd-33a1-4283-9b83-d34de651ec1d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

/- Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import Mathlib
import Definitions.hex_46.hex_44.Def_GaussianPropeller
import Definitions.hex_0a.hex_25.Def_OAI_Probability_GaussianPropeller_Dual
import Definitions.hex_4a.hex_f2.Def_OAI_Probability_GaussianPropeller_Attainment
import Definitions.hex_36.hex_7f.Def_HeilmanPropeller_MaximizesAmong
import Definitions.hex_75.hex_1a.Def_HeilmanPropeller_AchievesCk
import Theorems.hex_b0.hex_cd.Thm_OAI_GaussianPropeller_all_partitions
import Theorems.hex_87.hex_d0.Thm_OAI_GaussianPropeller_Reduction_width_three
import Theorems.hex_71.hex_d4.Thm_OAI_GaussianPropeller_Reduction_width_moments_of_optimal
import Theorems.hex_aa.hex_ce.Thm_OAI_GaussianPropeller_Reduction_pairing_le_width
import Theorems.hex_7b.hex_4c.Thm_OAI_GaussianPropeller_sum_centroid_eq_zero
import Theorems.hex_a5.hex_f8.Thm_HeilmanPropeller_lemma_2_1
import Theorems.hex_df.hex_c9.Thm_HeilmanPropeller_lemma_7_1
import Theorems.hex_a4.hex_9a.Thm_HeilmanPropeller_case_k2_bound
import Theorems.hex_d0.hex_46.Thm_HeilmanPropeller_case_k4_strict

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
open OAI.GaussianPropeller OAI.GaussianPropeller.Reduction

namespace Bridge612

noncomputable section

theorem value_le_univ {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (B : Fin k → Set (Space m))
    (hB : IsPartition B) : value B ≤ 9 / (8 * Real.pi) :=
  OAI.GaussianPropeller.all_partitions.1 m k hm hk B hB

theorem value_nonneg' {m k : ℕ} (B : Fin k → Set (Space m)) : 0 ≤ value B :=
  Finset.sum_nonneg fun i _ => sq_nonneg ‖centroid (B i)‖

theorem centroid_eq_zero_of_null {m : ℕ} {S : Set (Space m)} (hS : gaussian m S = 0) :
    centroid S = 0 := by
  unfold centroid
  rw [Measure.restrict_eq_zero.mpr hS, integral_zero_measure]

theorem norm_moments_sq' {m k : ℕ} (B : Fin k → Set (Space m)) :
    ‖moments B‖ ^ 2 = value B := by
  show ‖WithLp.toLp 2 (fun i => centroid (B i))‖ ^ 2 = value B
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

theorem integrable_id_gaussian' (m : ℕ) : Integrable (fun x : Space m => x) (gaussian m) :=
  IsGaussian.integrable_id (μ := stdGaussian (Space m))

theorem gaussian_hyperplane_null' {m : ℕ} (z : Space m) (hz : z ≠ 0) (c : ℝ) :
    gaussian m {x | ⟪z, x⟫ = c} = 0 := by
  let L : StrongDual ℝ (Space m) := innerSL ℝ z
  have hL : L ≠ 0 := by
    intro heq
    have hx : ⟪z, z⟫ = 0 := by
      have h := DFunLike.congr_fun heq z
      simpa [L] using h
    exact hz (inner_self_eq_zero.mp hx)
  have hv : (variance L (stdGaussian (Space m))).toNNReal ≠ 0 := by
    rw [variance_dual_stdGaussian]
    exact ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hL)))
  have instN : NullSingletonClass
      (gaussianReal (∫ x, L x ∂stdGaussian (Space m))
        (variance L (stdGaussian (Space m))).toNNReal) :=
    nullSingletonClass_gaussianReal hv
  have h := congrArg (fun μ : Measure ℝ => μ {c}) (IsGaussian.map_eq_gaussianReal
    (μ := stdGaussian (Space m)) L)
  rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton c),
    measure_singleton] at h
  exact h


theorem le_scoreMax' {m k : ℕ} [NeZero k] (v : Fin k → Space m) (i : Fin k) (x : Space m) :
    ⟪v i, x⟫ ≤ scoreMax v x :=
  Finset.le_sup' (fun j => ⟪v j, x⟫) (Finset.mem_univ i)

theorem integrable_scoreMax' {m k : ℕ} [NeZero k] (v : Tuple m k) :
    Integrable (scoreMax v.ofLp) (gaussian m) := by
  have hcont : Continuous (scoreMax v.ofLp) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty (fun _ _ => by fun_prop)
  apply ((integrable_id_gaussian' m).norm.const_mul ‖v‖).mono' hcont.aestronglyMeasurable
  refine Filter.Eventually.of_forall fun x => ?_
  obtain ⟨i, hi⟩ : ∃ i, ⟪v.ofLp i, x⟫ = scoreMax v.ofLp x := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ⟪v.ofLp i, x⟫)
    exact ⟨i, hi.symm⟩
  rw [← hi]
  refine (norm_inner_le_norm (v.ofLp i) x).trans ?_
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i) (norm_nonneg x)

/-- Winning-a.e. for an optimal partition, reproved from pairing/width platform lemmas. -/
theorem optimal_winning_ae' {m k : ℕ} [NeZero k] {A : Fin k → Set (Space m)}
    (hA : Optimal A) :
    ∀ᵐ x ∂gaussian m, ∀ i, x ∈ A i → ⟪centroid (A i), x⟫ =
      scoreMax (fun j => centroid (A j)) x := by
  classical
  let v := moments A
  let f (x : Space m) := ∑ i, (A i).indicator (fun x => ⟪v.ofLp i, x⟫) x
  have hvmom : ∀ i, v.ofLp i = centroid (A i) := fun i => rfl
  have hf : Integrable f (gaussian m) := by
    apply integrable_finsetSum
    intro i _
    exact ((integrable_id_gaussian' m).const_inner (v.ofLp i)).indicator (hA.1.1 i)
  have hle : f ≤ᵐ[gaussian m] scoreMax v.ofLp := by
    filter_upwards [hA.1.2] with x hx
    obtain ⟨i, hi, huniq⟩ := hx
    show (∑ j, (A j).indicator (fun x => ⟪v.ofLp j, x⟫) x) ≤ scoreMax v.ofLp x
    rw [Finset.sum_eq_single i]
    · simpa only [Set.indicator_of_mem hi] using le_scoreMax' v.ofLp i x
    · intro j _ hji
      exact Set.indicator_of_notMem (fun hj => hji (huniq j hj)) _
    · simp
  have hgap : (fun x => scoreMax v.ofLp x - f x) =ᵐ[gaussian m] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae
      (hle.mono fun x hx => sub_nonneg.mpr hx)
      ((integrable_scoreMax' v).sub hf)).mp
    rw [integral_sub (integrable_scoreMax' v) hf]
    have hi : (∫ x, f x ∂gaussian m) = value A := by
      have hpair : ⟪v, moments A⟫ = ∫ x, ∑ i, (A i).indicator (fun x => ⟪v.ofLp i, x⟫) x
          ∂gaussian m := by
        rw [PiLp.inner_apply, integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro i _
          rw [integral_indicator (hA.1.1 i),
            integral_inner ((integrable_id_gaussian' m).restrict (s := A i))]
          rfl
        · intro i _
          exact ((integrable_id_gaussian' m).const_inner (v.ofLp i)).indicator (hA.1.1 i)
      rw [← hpair, real_inner_self_eq_norm_sq, norm_moments_sq']
    rw [hi]; change width v - value A = 0; rw [OAI.GaussianPropeller.Reduction.width_moments_of_optimal hA]
    exact sub_eq_zero.mpr rfl
  filter_upwards [hgap, hA.1.2] with x hx hxA
  intro i hi
  obtain ⟨j, _, huniq⟩ := hxA
  have hiuniq : ∀ l, x ∈ A l → l = i := fun l hl => (huniq l hl).trans (huniq i hi).symm
  have hfx : f x = ⟪v.ofLp i, x⟫ := by
    show (∑ l, (A l).indicator (fun x => ⟪v.ofLp l, x⟫) x) = _
    rw [Finset.sum_eq_single i]
    · exact Set.indicator_of_mem hi _
    · intro l _ hli
      exact Set.indicator_of_notMem (fun hl => hli (hiuniq l hl)) _
    · simp
  change scoreMax v.ofLp x - f x = 0 at hx
  rw [hfx] at hx
  have hx' : ⟪v.ofLp i, x⟫ = scoreMax v.ofLp x := by
    have h2 : scoreMax v.ofLp x - ⟪v.ofLp i, x⟫ = 0 := hx
    exact (sub_eq_zero.mp h2).symm
  exact hx'

end

end Bridge612


open scoped RealInnerProductSpace

/-- sectorScores closed-cell formula, inlined from the upstream Attainment proof. -/
theorem sectorScores_closed' (m : ℕ) (hm : 2 ≤ m) (i : Fin 3) :
    closedCell (sectorScores m hm).ofLp i = propeller m 3 i := by
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := hm
  have hscore : ∀ x : Space m,
      ⟪(sectorScores m hm).ofLp 0, x⟫ = 2 * Real.sqrt 3 * coord 0 x ∧
      ⟪(sectorScores m hm).ofLp 1, x⟫ = -Real.sqrt 3 * coord 0 x + 3 * coord 1 x ∧
      ⟪(sectorScores m hm).ofLp 2, x⟫ = -Real.sqrt 3 * coord 0 x - 3 * coord 1 x := by
    intro x
    simp [sectorScores, axis0, axis1, coord, hm0, hm1,
      inner_add_left, inner_sub_left, inner_smul_left, EuclideanSpace.inner_single_left]
  ext x
  obtain ⟨h0, h1, h2⟩ := hscore x
  fin_cases i <;>
    simp [closedCell, propeller, Fin.forall_fin_succ, h0, h1, h2, abs_le] <;>
    constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith

/-- Equilateral moments from equality in the three-cell bound. -/
theorem equilateral_of_eq {m : ℕ} (A : Fin 3 → Set (Space m)) (hA : IsPartition A)
    (hF : value A = 9 / (8 * Real.pi)) (hOpt : Optimal A) :
    ‖centroid (A 0)‖^2 = ‖centroid (A 1)‖^2 ∧ ‖centroid (A 0)‖^2 = ‖centroid (A 2)‖^2 ∧
    ⟪centroid (A 0), centroid (A 1)⟫ = -(1/2) * ‖centroid (A 0)‖^2 ∧
    ⟪centroid (A 0), centroid (A 2)⟫ = -(1/2) * ‖centroid (A 0)‖^2 ∧
    ⟪centroid (A 1), centroid (A 2)⟫ = -(1/2) * ‖centroid (A 0)‖^2 := by
  have hsum := sum_centroid_eq_zero hA
  have hsum3 : centroid (A 0) + centroid (A 1) + centroid (A 2) = 0 := by
    simpa [Fin.sum_univ_three] using hsum
  have hw : width (moments A) = value A :=
    OAI.GaussianPropeller.Reduction.width_moments_of_optimal hOpt
  have hw3 := OAI.GaussianPropeller.Reduction.width_three (moments A)
  rw [hF] at hw
  rw [hw] at hw3
  set a := centroid (A 0) with ha
  set b := centroid (A 1) with hb
  set c := centroid (A 2) with hc
  set x := ‖a - b‖ with hx
  set y := ‖a - c‖ with hy
  set z := ‖b - c‖ with hz
  have hval : ‖a‖^2 + ‖b‖^2 + ‖c‖^2 = 9 / (8 * Real.pi) := by
    have := hF
    simp only [value, Fin.sum_univ_three] at this
    exact this
  have hper : (x + y + z)^2 = 9 * (9 / (8 * Real.pi)) := by
    have hs : (2 * Real.sqrt (2 * Real.pi))^2 = 8 * Real.pi := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hsqrt : Real.sqrt (2 * Real.pi) > 0 := Real.sqrt_pos.mpr (by positivity)
    have hw3' : 9 / (8 * Real.pi) = (x + y + z) / (2 * Real.sqrt (2 * Real.pi)) := hw3
    have h1 : x + y + z = 9 / (8 * Real.pi) * (2 * Real.sqrt (2 * Real.pi)) := by
      rw [hw3']; field_simp
    rw [h1, mul_pow, hs]
    field_simp
  have hid : x^2 + y^2 + z^2 = 3 * (‖a‖^2 + ‖b‖^2 + ‖c‖^2) - ‖a + b + c‖^2 := by
    simp only [hx, hy, hz, norm_sub_sq_real, norm_add_sq_real, inner_add_left, inner_sub_left]
    ring
  rw [hsum3, norm_zero] at hid
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hid
  have hcs : (x + y + z)^2 ≤ 3 * (x^2 + y^2 + z^2) := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]
  have hsum_sq : (x - y)^2 + (x - z)^2 + (y - z)^2 = 0 := by
    have h1 : (x + y + z)^2 = 3 * (x^2 + y^2 + z^2) := by rw [hper, hid, hval]; ring
    nlinarith only [h1]
  have heq1 : x = y := by
    have h1 := sq_nonneg (x - y)
    have h2 := sq_nonneg (x - z)
    have h3 := sq_nonneg (y - z)
    have : (x - y)^2 = 0 := by linarith only [hsum_sq, h1, h2, h3]
    simp only [sq_eq_zero_iff, sub_eq_zero] at this
    exact this
  have heq2 : x = z := by
    have h1 := sq_nonneg (x - y)
    have h2 := sq_nonneg (x - z)
    have h3 := sq_nonneg (y - z)
    have : (x - z)^2 = 0 := by linarith only [hsum_sq, h1, h2, h3]
    simp only [sq_eq_zero_iff, sub_eq_zero] at this
    exact this
  have hc0 : c = -(a + b) := by
    have h : c + (a + b) = 0 := by rw [← hsum3]; abel
    exact eq_neg_of_add_eq_zero_left h
  have hgram : ‖a‖^2 = ‖b‖^2 ∧ ‖a‖^2 = ‖c‖^2 ∧ ⟪a, b⟫ = -(1/2) * ‖a‖^2 := by
    have e1 : ‖a - b‖^2 = ‖a - c‖^2 := by rw [← hx, ← hy, heq1]
    have e2 : ‖a - b‖^2 = ‖b - c‖^2 := by rw [← hx, ← hz, heq2]
    simp only [norm_sub_sq_real, real_inner_self_eq_norm_sq] at e1 e2
    rw [hc0] at e1 e2
    simp only [norm_neg, norm_add_sq_real, inner_neg_right, inner_add_right, inner_add_left,
      inner_sub_left, inner_sub_right] at e1 e2
    have e1' : ⟪b, a⟫ = ⟪a, b⟫ := (real_inner_comm b a).symm
    have hba : ⟪a + b, a⟫ = ‖a‖^2 + ⟪b, a⟫ := by
      rw [inner_add_left, real_inner_self_eq_norm_sq]
    have hab2 : ⟪a + b, b⟫ = ⟪a, b⟫ + ‖b‖^2 := by
      rw [inner_add_left, real_inner_self_eq_norm_sq]
    have haa : ⟪a, a⟫ = ‖a‖^2 := real_inner_self_eq_norm_sq a
    have hbb : ⟪b, b⟫ = ‖b‖^2 := real_inner_self_eq_norm_sq b
    have hcc : ‖c‖^2 = ‖a‖^2 + 2 * ⟪a, b⟫ + ‖b‖^2 := by
      rw [hc0, norm_neg, norm_add_sq_real]
    constructor
    · linarith only [e1, e2, e1', hba, hab2, haa, hbb, hcc]
    constructor
    · linarith only [e1, e2, e1', hba, hab2, haa, hbb, hcc]
    · linarith only [e1, e2, e1', hba, hab2, haa, hbb, hcc]
  obtain ⟨h01, h02, h012⟩ := hgram
  refine ⟨h01, h02, h012, ?_, ?_⟩
  · have : ⟪a, c⟫ = ⟪a, -(a + b)⟫ := by rw [hc0]
    simp only [inner_neg_right, inner_add_right, real_inner_self_eq_norm_sq] at this
    rw [this, h012]; ring
  · have : ⟪b, c⟫ = ⟪b, -(a + b)⟫ := by rw [hc0]
    simp only [inner_neg_right, inner_add_right, real_inner_self_eq_norm_sq] at this
    rw [this, show ⟪b, a⟫ = ⟪a, b⟫ from (real_inner_comm b a).symm, h012, h01]; ring



open scoped RealInnerProductSpace

/-- Sector scores form an equilateral centred triple with squared norm 12 each. -/
theorem sector_gram (m : ℕ) (hm : 2 ≤ m) :
    (‖(sectorScores m hm).ofLp 0‖^2 = 12 ∧ ‖(sectorScores m hm).ofLp 1‖^2 = 12 ∧
     ‖(sectorScores m hm).ofLp 2‖^2 = 12) ∧
    ⟪(sectorScores m hm).ofLp 0, (sectorScores m hm).ofLp 1⟫ = -6 ∧
    ⟪(sectorScores m hm).ofLp 0, (sectorScores m hm).ofLp 2⟫ = -6 ∧
    ⟪(sectorScores m hm).ofLp 1, (sectorScores m hm).ofLp 2⟫ = -6 ∧
    (sectorScores m hm).ofLp 0 + (sectorScores m hm).ofLp 1 + (sectorScores m hm).ofLp 2 = 0 := by
  have h00 : ⟪axis0 m hm, axis0 m hm⟫ = 1 := by
    simp [axis0, EuclideanSpace.inner_single_left]
  have h11 : ⟪axis1 m hm, axis1 m hm⟫ = 1 := by
    simp [axis1, EuclideanSpace.inner_single_left]
  have h01 : ⟪axis0 m hm, axis1 m hm⟫ = 0 := by
    simp [axis0, axis1, EuclideanSpace.inner_single_left]
  have h10 : ⟪axis1 m hm, axis0 m hm⟫ = 0 := by
    simp [axis0, axis1, EuclideanSpace.inner_single_left]
  have hs3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hn (x : Space m) : ‖x‖^2 = ⟪x, x⟫ := (real_inner_self_eq_norm_sq x).symm
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [sectorScores, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_three, hn,
      inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, h00, h01, h10, h11, starRingEnd_apply, star_trivial]
  · nlinarith only [hs3]
  · nlinarith only [hs3]
  · nlinarith only [hs3]
  · nlinarith only [hs3]
  · nlinarith only [hs3]
  · nlinarith only [hs3]
  · show (sectorScores m hm).ofLp 0 + (sectorScores m hm).ofLp 1 + (sectorScores m hm).ofLp 2 = 0
    simp only [sectorScores, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_three]
    module


namespace Bridge612

open scoped RealInnerProductSpace

/-- Extend an orthonormal pair (indices `0,1` of a `Fin m` family) to a full basis. -/
theorem extend_pair {m : ℕ} (hm : 2 ≤ m) (w : Fin m → Space m)
    (hw : ∀ i j : Fin m, i.val < 2 → j.val < 2 → i ≠ j → ⟪w i, w j⟫ = 0)
    (hn : ∀ i : Fin m, i.val < 2 → ‖w i‖ = 1) :
    ∃ b : OrthonormalBasis (Fin m) ℝ (Space m),
      b ⟨0, by omega⟩ = w ⟨0, by omega⟩ ∧ b ⟨1, by omega⟩ = w ⟨1, by omega⟩ := by
  have hcard : Module.finrank ℝ (Space m) = Fintype.card (Fin m) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  have horth : Orthonormal ℝ ({i : Fin m | i.val < 2}.domRestrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    by_cases hij : i = j
    · subst hij
      simp [hn i hi]
    · have hne : (⟨i, hi⟩ : {x : Fin m // x.val < 2}) ≠ ⟨j, hj⟩ := by
        intro h; exact hij (by simpa using congrArg Subtype.val h)
      simp [hne, hw i j hi hj (fun h => hij h)]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  exact ⟨b, hb _ (by simp), hb _ (by simp)⟩

/-- det of a linear isometry equiv is ±1. -/
theorem det_isometry_abs {m : ℕ} (R : Space m ≃ₗᵢ[ℝ] Space m) :
    |LinearMap.det (R.toLinearEquiv : Space m →ₗ[ℝ] Space m)| = 1 := by
  have h1 : (R.toLinearEquiv : Space m →ₗ[ℝ] Space m).normDet = 1 :=
    LinearIsometry.normDet_eq_one R.toLinearIsometry
  rw [LinearMap.normDet_eq_norm_det, Real.norm_eq_abs] at h1
  exact h1

theorem neg_basis_det_equiv {m : ℕ} (b b' : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) (last : Fin m)
    (hfix : ∀ i, i ≠ last → b' i = b i) (hneg : b' last = -b last) :
    LinearMap.det ((b.equiv b' (Equiv.refl (Fin m))).toLinearEquiv :
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) = -1 := by
  classical
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis
      ((b.equiv b' (Equiv.refl (Fin m))).toLinearMap)
      = Matrix.diagonal (fun i => if i = last then (-1:ℝ) else 1) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Matrix.diagonal]
    have h1 : ((b.equiv b' (Equiv.refl (Fin m))).toLinearMap) (b.toBasis j) = b' j := by
      show (b.equiv b' (Equiv.refl (Fin m))) (b j) = b' j
      exact OrthonormalBasis.equiv_apply_basis b b' (Equiv.refl (Fin m)) j
    rw [h1]
    by_cases hj : j = last
    · rw [hj, hneg]
      by_cases hi : i = last
      · rw [hi]; simp [Module.Basis.repr_self]
      · rw [show b.toBasis.repr (-b last) i = - b.toBasis.repr (b last) i from by simp [map_neg]]
        simp [Module.Basis.repr_self, hi]
    · rw [hfix j hj]
      by_cases hi : i = j
      · rw [hi]; simp [Module.Basis.repr_self, hj]
      · simp [Module.Basis.repr_self, hi, hj]
  have hdet : LinearMap.det ((b.equiv b' (Equiv.refl (Fin m))).toLinearMap)
      = (Matrix.diagonal (fun i => if i = last then (-1:ℝ) else 1)).det := by
    rw [← LinearMap.det_toMatrix b.toBasis]
    congr 1
  rw [show ((b.equiv b' (Equiv.refl (Fin m))).toLinearEquiv : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
      = ((b.equiv b' (Equiv.refl (Fin m))).toLinearMap) from rfl] at *
  rw [hdet, Matrix.det_diagonal]
  rw [Finset.prod_eq_single last (fun i _ hi => by simp [hi]) (by simp)]
  simp


/-- The rotation transporting sector scores to a scaled equilateral triple. -/
theorem exists_rot_z {m : ℕ} (hm : 2 ≤ m) (z : Fin 3 → Space m)
    (hzz : ⟪z 0, z 0⟫ = ⟪z 1, z 1⟫ ∧ ⟪z 0, z 0⟫ = ⟪z 2, z 2⟫ ∧
      ⟪z 0, z 1⟫ = -(1/2) * ⟪z 0, z 0⟫ ∧ ⟪z 0, z 2⟫ = -(1/2) * ⟪z 0, z 0⟫ ∧
      ⟪z 1, z 2⟫ = -(1/2) * ⟪z 0, z 0⟫ ∧ z 0 + z 1 + z 2 = 0 ∧ z 0 ≠ 0) :
    ∃ R : Space m ≃ₗᵢ[ℝ] Space m, ∃ τ : Equiv.Perm (Fin 3),
      (∀ i, R ((sectorScores m hm).ofLp i) =
        (((Real.sqrt 12) / ‖z 0‖) • z (τ i))) ∧
      LinearMap.det (R.toLinearEquiv : Space m →ₗ[ℝ] Space m) = 1 := by
  obtain ⟨h01n, h02n, h01, h02, h12, hsum, hz0⟩ := hzz
  obtain ⟨⟨hs0, hs1, hs2⟩, hs01, hs02, hs12, hssum⟩ := sector_gram m hm
  have hznpos : 0 < ‖z 0‖ := norm_pos_iff.mpr hz0
  have hzn : ‖z 0‖ ≠ 0 := ne_of_gt hznpos
  have hs3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3pos : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h12eq : (Real.sqrt 12) = 2 * Real.sqrt 3 := by
    rw [show (12:ℝ) = 2^2 * 3 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  -- abbreviations for the two orthonormal pairs
  set u0 : Space m := (‖z 0‖⁻¹) • z 0 with hu0
  set u1 : Space m := ((Real.sqrt 3 * ‖z 0‖)⁻¹) • (z 0 + (2:ℝ) • z 1) with hu1
  have hz00 : ⟪z 0, z 0⟫ = ‖z 0‖^2 := real_inner_self_eq_norm_sq _
  have hu0n : ‖u0‖ = 1 := by
    rw [hu0, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hznpos), inv_mul_cancel₀ hzn]
  have hu1n : ‖u1‖ = 1 := by
    have hnorm : ‖z 0 + (2:ℝ) • z 1‖^2 = 3 * ‖z 0‖^2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have h11 : ⟪z 1, z 1⟫ = ‖z 0‖^2 := by rw [← h01n, hz00]
      rw [hz00] at h01
      simp only [inner_smul_right]
      have h11n : ‖z 1‖^2 = ‖z 0‖^2 := by rw [← real_inner_self_eq_norm_sq]; exact h11
      nlinarith only [h01, h11n]
    have hnorm' : ‖z 0 + (2:ℝ) • z 1‖ = Real.sqrt 3 * ‖z 0‖ := by
      have hsq : (Real.sqrt 3 * ‖z 0‖)^2 = 3 * ‖z 0‖^2 := by
        rw [mul_pow, hs3]
      have hnn : 0 ≤ ‖z 0 + (2:ℝ) • z 1‖ := norm_nonneg _
      have hnn2 : 0 ≤ Real.sqrt 3 * ‖z 0‖ := mul_nonneg hs3pos.le hznpos.le
      nlinarith only [hnorm, hsq, hnn, hnn2,
        sq_nonneg (‖z 0 + (2:ℝ) • z 1‖ - Real.sqrt 3 * ‖z 0‖),
        mul_nonneg hnn hnn2]
    rw [hu1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos hs3pos hznpos)), hnorm']
    exact inv_mul_cancel₀ (mul_ne_zero (ne_of_gt hs3pos) hzn)
  have hu01 : ⟪u0, u1⟫ = 0 := by
    rw [hu0, hu1, inner_smul_left, inner_smul_right, inner_add_right, inner_smul_right, h01]
    rw [hz00] at h01
    field_simp
    nlinarith only [h01]
  -- axis orthonormality
  have hax0 : ‖axis0 m hm‖ = 1 := by simp [axis0]
  have hax1 : ‖axis1 m hm‖ = 1 := by simp [axis1]
  have hax01 : ⟪axis0 m hm, axis1 m hm⟫ = 0 := by
    simp [axis0, axis1, EuclideanSpace.inner_single_left]
  -- full families
  set wZ : Fin m → Space m := fun j =>
    if j = ⟨0, by omega⟩ then u0 else if j = ⟨1, by omega⟩ then u1 else 0 with hwZ
  set wS : Fin m → Space m := fun j =>
    if j = ⟨0, by omega⟩ then axis0 m hm else if j = ⟨1, by omega⟩ then axis1 m hm else 0 with hwS
  have hwZ_n : ∀ i : Fin m, i.val < 2 → ‖wZ i‖ = 1 := by
    intro i hi
    have hi01 : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
      have : i.val = 0 ∨ i.val = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hi01 with hi0 | hi1
    · rw [hi0]; simp [hwZ, hu0n]
    · rw [hi1]
      have hne : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
      simp [hwZ, hne, hu1n]
  have hwZ_o : ∀ i j : Fin m, i.val < 2 → j.val < 2 → i ≠ j → ⟪wZ i, wZ j⟫ = 0 := by
    intro i j hi hj hij
    have hi01 : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
      have : i.val = 0 ∨ i.val = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    have hj01 : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
      have : j.val = 0 ∨ j.val = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hi01 with hi0 | hi1 <;> rcases hj01 with hj0 | hj1
    · exact absurd (hi0.trans hj0.symm) hij
    · rw [hi0, hj1]
      have hne : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [hwZ, hne, hu01]
    · rw [hi1, hj0]
      have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [hwZ, hne, hu01, real_inner_comm u0 u1]
    · exact absurd (hi1.trans hj1.symm) hij
  have hwS_n : ∀ i : Fin m, i.val < 2 → ‖wS i‖ = 1 := by
    intro i hi
    have hi01 : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
      have : i.val = 0 ∨ i.val = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hi01 with hi0 | hi1
    · rw [hi0]; simp [hwS, hax0]
    · rw [hi1]
      have hne : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
      simp [hwS, hne, hax1]
  have hwS_o : ∀ i j : Fin m, i.val < 2 → j.val < 2 → i ≠ j → ⟪wS i, wS j⟫ = 0 := by
    intro i j hi hj hij
    have hi01 : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
      have : i.val = 0 ∨ i.val = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    have hj01 : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
      have : j.val = 0 ∨ j.val = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hi01 with hi0 | hi1 <;> rcases hj01 with hj0 | hj1
    · exact absurd (hi0.trans hj0.symm) hij
    · rw [hi0, hj1]
      have hne : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [hwS, hne, hax01]
    · rw [hi1, hj0]
      have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [hwS, hne, real_inner_comm (axis0 m hm) (axis1 m hm), hax01]
    · exact absurd (hi1.trans hj1.symm) hij
  obtain ⟨bS, hbS0, hbS1⟩ := extend_pair hm wS hwS_o hwS_n
  obtain ⟨bZ, hbZ0, hbZ1⟩ := extend_pair hm wZ hwZ_o hwZ_n
  -- candidate isometries
  set R0 : Space m ≃ₗᵢ[ℝ] Space m := bS.equiv bZ (Equiv.refl (Fin m)) with hR0
  have hR0map : ∀ i, R0 (bS i) = bZ i := fun i => by simp [hR0]
  have hscore : ∀ i, R0 ((sectorScores m hm).ofLp i) = ((Real.sqrt 12) / ‖z 0‖) • z i := by
    intro i
    -- sectorScores components in axis0/axis1, images R0(axis0)=u0, R0(axis1)=u1 via hbS, hbZ
    have hRax0 : R0 (axis0 m hm) = u0 := by
      have h1 : bS ⟨0, by omega⟩ = axis0 m hm := by rw [hbS0]; simp [hwS]
      have h2 : bZ ⟨0, by omega⟩ = u0 := by rw [hbZ0]; simp [hwZ]
      rw [← h1, hR0map, h2]
    have hRax1 : R0 (axis1 m hm) = u1 := by
      have h1 : bS ⟨1, by omega⟩ = axis1 m hm := by
        rw [hbS1]; have hne : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
        simp [hwS, hne]
      have h2 : bZ ⟨1, by omega⟩ = u1 := by
        rw [hbZ1]; have hne : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
        simp [hwZ, hne]
      rw [← h1, hR0map, h2]
    have hsec : ∀ j : Fin 3, (sectorScores m hm).ofLp j =
        ![ (2 * Real.sqrt 3) • axis0 m hm,
           (-Real.sqrt 3) • axis0 m hm + (3 : ℝ) • axis1 m hm,
           (-Real.sqrt 3) • axis0 m hm - (3 : ℝ) • axis1 m hm] j := fun j => rfl
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
      have hlt := i.isLt
      have hv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases hv with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rw [hsec i]
    rcases hi3 with hi | hi | hi <;> rw [hi]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, map_smul, map_add, map_sub]
      rw [hRax0, hu0, h12eq, smul_smul]
      congr 1
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, map_smul, map_add, map_sub]
      rw [hRax0, hRax1, hu0, hu1, h12eq]
      have hz2 : z 2 = -(z 0 + z 1) := by
        have h : z 2 + (z 0 + z 1) = 0 := by rw [← hsum]; abel
        exact eq_neg_of_add_eq_zero_left h
      have hcoef : (3:ℝ) * (Real.sqrt 3)⁻¹ = Real.sqrt 3 := by
        have h : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        field_simp
        linarith [h]
      have h1c : (3:ℝ) * (‖z 0‖⁻¹ * (Real.sqrt 3)⁻¹) = Real.sqrt 3 * ‖z 0‖⁻¹ := by
        linear_combination ‖z 0‖⁻¹ * hcoef
      have h2c : (3:ℝ) * (‖z 0‖⁻¹ * (Real.sqrt 3)⁻¹ * 2) = (2 * Real.sqrt 3) / ‖z 0‖ := by
        rw [div_eq_mul_inv]
        linear_combination 2 * h1c
      simp only [smul_smul, smul_add, mul_inv_rev]
      rw [h1c, h2c]
      module
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, map_smul, map_add, map_sub]
      rw [hRax0, hRax1, hu0, hu1, h12eq]
      have hz2 : z 2 = -(z 0 + z 1) := by
        have h : z 2 + (z 0 + z 1) = 0 := by rw [← hsum]; abel
        exact eq_neg_of_add_eq_zero_left h
      rw [hz2]
      have hcoef : (3:ℝ) * (Real.sqrt 3)⁻¹ = Real.sqrt 3 := by
        have h : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        field_simp
        linarith [h]
      have h1c : (3:ℝ) * (‖z 0‖⁻¹ * (Real.sqrt 3)⁻¹) = Real.sqrt 3 * ‖z 0‖⁻¹ := by
        linear_combination ‖z 0‖⁻¹ * hcoef
      have h2c : (3:ℝ) * (‖z 0‖⁻¹ * (Real.sqrt 3)⁻¹ * 2) = (2 * Real.sqrt 3) / ‖z 0‖ := by
        rw [div_eq_mul_inv]
        linear_combination 2 * h1c
      simp only [smul_smul, smul_add, smul_neg, mul_inv_rev]
      rw [h1c, h2c]
      module
  -- determinant ±1; flip last basis vector if needed
  have hdet0 : LinearMap.det (R0.toLinearEquiv : Space m →ₗ[ℝ] Space m) = 1 ∨
      LinearMap.det (R0.toLinearEquiv : Space m →ₗ[ℝ] Space m) = -1 := by
    have h := det_isometry_abs R0
    rw [abs_eq (by norm_num : (0:ℝ) ≤ 1)] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr h
  rcases hdet0 with hd | hd
  · exact ⟨R0, 1, by simpa using hscore, hd⟩
  · -- det = -1: compose with a reflection F of determinant -1.
    by_cases hm2 : m = 2
    · -- F negates axis1 (bS ⟨1⟩), fixes bS ⟨0⟩ = axis0; swaps sector scores 1 and 2.
      subst hm2
      set last1 : Fin 2 := ⟨1, by omega⟩ with hlast1
      set v : Fin 2 → Space 2 := fun i => if i = last1 then -bS i else bS i with hvdef
      have hv : ∀ i, v i = if i = last1 then -bS i else bS i := fun i => rfl
      have horth : Orthonormal ℝ v := by
        rw [orthonormal_iff_ite]
        intro i j
        have hb := bS.orthonormal
        rw [orthonormal_iff_ite] at hb
        by_cases hij : i = j
        · subst hij
          rw [hv i]
          by_cases h : i = last1 <;> simp [h, hb i i]
        · have h2 : ⟪bS i, bS j⟫ = 0 := by rw [hb i j]; simp [hij]
          rw [hv i, hv j]
          by_cases hi : i = last1
          · have hj : j ≠ last1 := fun h => hij (hi.trans h.symm)
            have h3 : ⟪bS last1, bS j⟫ = 0 := by rw [← hi]; exact h2
            simp only [hi, hj, ↓reduceIte, if_false, inner_neg_left]
            rw [h3]; simp [show last1 ≠ j from fun h => hj h.symm]
          · by_cases hj : j = last1
            · have h3 : ⟪bS i, bS last1⟫ = 0 := by rw [← hj]; exact h2
              simp only [hi, hj, ↓reduceIte, if_false, inner_neg_right]
              rw [h3]; simp [hij]
            · simp only [hi, hj, if_false, h2, hij]
      have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
        intro x _
        have hx : x ∈ Submodule.span ℝ (Set.range bS) := by
          have h : Submodule.span ℝ (Set.range bS) = ⊤ := by
            rw [← bS.toBasis.span_eq]; rfl
          rw [h]; exact Submodule.mem_top
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨i, rfl⟩ := hy
          by_cases h : i = last1
          · subst h
            have hv1 : v last1 = -bS last1 := by rw [hv last1]; simp
            have hmem : v last1 ∈ Submodule.span ℝ (Set.range v) :=
              Submodule.subset_span ⟨last1, rfl⟩
            rw [hv1] at hmem
            exact neg_mem_iff.mp hmem
          · have hv1 : v i = bS i := by rw [hv i]; simp [h]
            rw [← hv1]
            exact Submodule.subset_span ⟨i, rfl⟩
        | zero => exact Submodule.zero_mem _
        | add x y _ _ hx hy => exact Submodule.add_mem _ (hx Submodule.mem_top) (hy Submodule.mem_top)
        | smul a x _ hx => exact Submodule.smul_mem _ a (hx Submodule.mem_top)
      set bS' := OrthonormalBasis.mk horth hspan with hbS'
      have hbS'val : ∀ i, bS' i = v i := fun i => congrFun (OrthonormalBasis.coe_mk horth hspan) i
      set F : Space 2 ≃ₗᵢ[ℝ] Space 2 := bS.equiv bS' (Equiv.refl (Fin 2)) with hFdef
      set R1 : Space 2 ≃ₗᵢ[ℝ] Space 2 := F.trans R0 with hR1def
      have hFdet : LinearMap.det (F.toLinearEquiv : Space 2 →ₗ[ℝ] Space 2) = -1 := by
        rw [hFdef]
        apply neg_basis_det_equiv bS bS' last1
        · intro i hi
          rw [hbS'val i, hv i]
          simp [hi]
        · rw [hbS'val last1, hv last1]
          simp
      have hFfix0 : F (axis0 2 hm) = axis0 2 hm := by
        have h1 : bS ⟨0, by omega⟩ = axis0 2 hm := by
          have := hbS0; simp [hwS] at this ⊢; exact this
        have h2 : bS' ⟨0, by omega⟩ = bS ⟨0, by omega⟩ := by
          rw [hbS'val, hv (⟨0, by omega⟩ : Fin 2)]
          have hne : (⟨0, by omega⟩ : Fin 2) ≠ last1 := by
            intro h; have := congrArg Fin.val h; simp [hlast1] at this
          simp only [hne, ↓reduceIte]
        have h3 : (bS.equiv bS' (Equiv.refl (Fin 2))) (bS ⟨0, by omega⟩) = bS' ⟨0, by omega⟩ :=
          OrthonormalBasis.equiv_apply_basis bS bS' (Equiv.refl (Fin 2)) ⟨0, by omega⟩
        rw [hFdef]
        rw [← h1, h3, h2, h1]
      have hFneg1 : F (axis1 2 hm) = -axis1 2 hm := by
        have h1 : bS ⟨1, by omega⟩ = axis1 2 hm := by
          have := hbS1
          have hne : (⟨1, by omega⟩ : Fin 2) ≠ ⟨0, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this
          simp [hwS, hne] at this
          exact this
        have h2 : bS' ⟨1, by omega⟩ = -bS ⟨1, by omega⟩ := by
          rw [hbS'val]
          have heq : (⟨1, by omega⟩ : Fin 2) = last1 := rfl
          rw [hv, if_pos heq]
        have h3 : (bS.equiv bS' (Equiv.refl (Fin 2))) (bS ⟨1, by omega⟩) = bS' ⟨1, by omega⟩ :=
          OrthonormalBasis.equiv_apply_basis bS bS' (Equiv.refl (Fin 2)) ⟨1, by omega⟩
        rw [hFdef, ← h1, h3, h2, h1]
      -- R1 sends sector 0 to lam z0, sector 1 to lam z2, sector 2 to lam z1 (swap via Equiv.swap 1 2 composed? τ = swap)
      refine ⟨R1, Equiv.swap 1 2, ?_, ?_⟩
      · intro i
        have hsec : ∀ j : Fin 3, (sectorScores 2 hm).ofLp j =
            ![ (2 * Real.sqrt 3) • axis0 2 hm,
               (-Real.sqrt 3) • axis0 2 hm + (3 : ℝ) • axis1 2 hm,
               (-Real.sqrt 3) • axis0 2 hm - (3 : ℝ) • axis1 2 hm] j := fun j => rfl
        have hR0ax : ∀ j : Fin 3, True := fun j => trivial
        -- use hscore for s0,s2 images via F
        have hFs : ∀ j : Fin 3, F ((sectorScores 2 hm).ofLp j) =
            (sectorScores 2 hm).ofLp (Equiv.swap (1 : Fin 3) 2 j) := by
          intro j
          rw [hsec j, hsec (Equiv.swap (1 : Fin 3) 2 j)]
          have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by
            have hlt := j.isLt
            have hv1 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
            rcases hv1 with h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr (Fin.ext h))
          rcases hj3 with hj | hj | hj <;> rw [hj]
          · rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 3) ≠ 1) (by decide : (0:Fin 3) ≠ 2)]
            simp only [Matrix.cons_val_zero, map_smul, hFfix0]
          · rw [show Equiv.swap (1:Fin 3) 2 (1:Fin 3) = 2 from Equiv.swap_apply_left 1 2]
            have e1 : (![(2 * Real.sqrt 3) • axis0 2 hm, -Real.sqrt 3 • axis0 2 hm + (3:ℝ) • axis1 2 hm,
                -Real.sqrt 3 • axis0 2 hm - (3:ℝ) • axis1 2 hm] (1 : Fin 3))
                = -Real.sqrt 3 • axis0 2 hm + (3:ℝ) • axis1 2 hm := rfl
            have e2 : (![(2 * Real.sqrt 3) • axis0 2 hm, -Real.sqrt 3 • axis0 2 hm + (3:ℝ) • axis1 2 hm,
                -Real.sqrt 3 • axis0 2 hm - (3:ℝ) • axis1 2 hm] (2 : Fin 3))
                = -Real.sqrt 3 • axis0 2 hm - (3:ℝ) • axis1 2 hm := rfl
            rw [e1, e2, map_add, map_smul, map_smul, hFfix0, hFneg1]
            module
          · rw [show Equiv.swap (1:Fin 3) 2 (2:Fin 3) = 1 from Equiv.swap_apply_right 1 2]
            have e1 : (![(2 * Real.sqrt 3) • axis0 2 hm, -Real.sqrt 3 • axis0 2 hm + (3:ℝ) • axis1 2 hm,
                -Real.sqrt 3 • axis0 2 hm - (3:ℝ) • axis1 2 hm] (2 : Fin 3))
                = -Real.sqrt 3 • axis0 2 hm - (3:ℝ) • axis1 2 hm := rfl
            have e2 : (![(2 * Real.sqrt 3) • axis0 2 hm, -Real.sqrt 3 • axis0 2 hm + (3:ℝ) • axis1 2 hm,
                -Real.sqrt 3 • axis0 2 hm - (3:ℝ) • axis1 2 hm] (1 : Fin 3))
                = -Real.sqrt 3 • axis0 2 hm + (3:ℝ) • axis1 2 hm := rfl
            rw [e1, e2, map_sub, map_smul, map_smul, hFfix0, hFneg1]
            module
        show R1 ((sectorScores 2 hm).ofLp i) = _ • z (Equiv.swap 1 2 i)
        rw [hR1def]
        simp only [LinearIsometryEquiv.trans_apply]
        rw [hFs i]
        have := hscore (Equiv.swap (1 : Fin 3) 2 i)
        rw [this]
      · have hdettrans : LinearMap.det (R1.toLinearEquiv : Space 2 →ₗ[ℝ] Space 2)
            = LinearMap.det (F.toLinearEquiv : Space 2 →ₗ[ℝ] Space 2) *
              LinearMap.det (R0.toLinearEquiv : Space 2 →ₗ[ℝ] Space 2) := by
          rw [hR1def]
          show LinearMap.det ((F.trans R0).toLinearEquiv : Space 2 →ₗ[ℝ] Space 2) = _
          have h1 : ((F.trans R0).toLinearEquiv : Space 2 →ₗ[ℝ] Space 2)
              = (R0.toLinearEquiv : Space 2 →ₗ[ℝ] Space 2) ∘ₗ
                (F.toLinearEquiv : Space 2 →ₗ[ℝ] Space 2) := rfl
          rw [h1, LinearMap.det_comp, mul_comm]
        rw [hdettrans, hFdet, hd]
        norm_num
    · -- m ≥ 3: flip basis vector last = ⟨m-1⟩ (val ≥ 2), fixes axis0, axis1
      have hm3 : 3 ≤ m := by omega
      set last : Fin m := ⟨m - 1, by omega⟩ with hlast
      set v : Fin m → Space m := fun i => if i = last then -bS i else bS i with hvdef
      have hv : ∀ i, v i = if i = last then -bS i else bS i := fun i => rfl
      have horth : Orthonormal ℝ v := by
        rw [orthonormal_iff_ite]
        intro i j
        have hb := bS.orthonormal
        rw [orthonormal_iff_ite] at hb
        by_cases hij : i = j
        · subst hij
          rw [hv i]
          by_cases h : i = last <;> simp [h, hb i i]
        · have h2 : ⟪bS i, bS j⟫ = 0 := by rw [hb i j]; simp [hij]
          rw [hv i, hv j]
          by_cases hi : i = last
          · have hj : j ≠ last := fun h => hij (hi.trans h.symm)
            have h3 : ⟪bS last, bS j⟫ = 0 := by rw [← hi]; exact h2
            simp only [hi, hj, ↓reduceIte, if_false, inner_neg_left]
            rw [h3]; simp [show last ≠ j from fun h => hj h.symm]
          · by_cases hj : j = last
            · have h3 : ⟪bS i, bS last⟫ = 0 := by rw [← hj]; exact h2
              simp only [hi, hj, ↓reduceIte, if_false, inner_neg_right]
              rw [h3]; simp [hij]
            · simp only [hi, hj, if_false, h2, hij]
      have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
        intro x _
        have hx : x ∈ Submodule.span ℝ (Set.range bS) := by
          have h : Submodule.span ℝ (Set.range bS) = ⊤ := by
            rw [← bS.toBasis.span_eq]; rfl
          rw [h]; exact Submodule.mem_top
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨i, rfl⟩ := hy
          by_cases h : i = last
          · subst h
            have hv1 : v last = -bS last := by rw [hv last]; simp
            have hmem : v last ∈ Submodule.span ℝ (Set.range v) :=
              Submodule.subset_span ⟨last, rfl⟩
            rw [hv1] at hmem
            exact neg_mem_iff.mp hmem
          · have hv1 : v i = bS i := by rw [hv i]; simp [h]
            rw [← hv1]
            exact Submodule.subset_span ⟨i, rfl⟩
        | zero => exact Submodule.zero_mem _
        | add x y _ _ hx hy => exact Submodule.add_mem _ (hx Submodule.mem_top) (hy Submodule.mem_top)
        | smul a x _ hx => exact Submodule.smul_mem _ a (hx Submodule.mem_top)
      set bS' := OrthonormalBasis.mk horth hspan with hbS'
      have hbS'val : ∀ i, bS' i = v i := fun i => congrFun (OrthonormalBasis.coe_mk horth hspan) i
      set F : Space m ≃ₗᵢ[ℝ] Space m := bS.equiv bS' (Equiv.refl (Fin m)) with hFdef
      set R1 : Space m ≃ₗᵢ[ℝ] Space m := F.trans R0 with hR1def
      have hFdet : LinearMap.det (F.toLinearEquiv : Space m →ₗ[ℝ] Space m) = -1 := by
        rw [hFdef]
        apply neg_basis_det_equiv bS bS' last
        · intro i hi
          rw [hbS'val i, hv i]
          simp [hi]
        · rw [hbS'val last, hv last]
          simp
      have hlast0 : (⟨0, by omega⟩ : Fin m) ≠ last := by
        intro h; have := congrArg Fin.val h; simp [hlast] at this; omega
      have hlast1 : (⟨1, by omega⟩ : Fin m) ≠ last := by
        intro h; have := congrArg Fin.val h; simp [hlast] at this; omega
      have hbS0' : bS ⟨0, by omega⟩ = axis0 m hm := by
        have := hbS0; simp [hwS] at this ⊢; exact this
      have hbS1' : bS ⟨1, by omega⟩ = axis1 m hm := by
        have := hbS1
        have hne : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        simp [hwS, hne] at this
        exact this
      have hFfix0 : F (axis0 m hm) = axis0 m hm := by
        have h2 : bS' ⟨0, by omega⟩ = bS ⟨0, by omega⟩ := by
          rw [hbS'val, hv (⟨0, by omega⟩ : Fin m)]
          simp only [hlast0, ↓reduceIte]
        have h3 : (bS.equiv bS' (Equiv.refl (Fin m))) (bS ⟨0, by omega⟩) = bS' ⟨0, by omega⟩ :=
          OrthonormalBasis.equiv_apply_basis bS bS' (Equiv.refl (Fin m)) ⟨0, by omega⟩
        rw [hFdef, ← hbS0', h3, h2, hbS0']
      have hFfix1 : F (axis1 m hm) = axis1 m hm := by
        have h2 : bS' ⟨1, by omega⟩ = bS ⟨1, by omega⟩ := by
          rw [hbS'val, hv (⟨1, by omega⟩ : Fin m)]
          simp only [hlast1, ↓reduceIte]
        have h3 : (bS.equiv bS' (Equiv.refl (Fin m))) (bS ⟨1, by omega⟩) = bS' ⟨1, by omega⟩ :=
          OrthonormalBasis.equiv_apply_basis bS bS' (Equiv.refl (Fin m)) ⟨1, by omega⟩
        rw [hFdef, ← hbS1', h3, h2, hbS1']
      refine ⟨R1, 1, ?_, ?_⟩
      · intro i
        have hFs : F ((sectorScores m hm).ofLp i) = (sectorScores m hm).ofLp i := by
          have hsec : ∀ j : Fin 3, (sectorScores m hm).ofLp j =
              ![ (2 * Real.sqrt 3) • axis0 m hm,
                 (-Real.sqrt 3) • axis0 m hm + (3 : ℝ) • axis1 m hm,
                 (-Real.sqrt 3) • axis0 m hm - (3 : ℝ) • axis1 m hm] j := fun j => rfl
          rw [hsec i]
          have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
            have hlt := i.isLt
            have hv1 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
            rcases hv1 with h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr (Fin.ext h))
          rcases hi3 with hi | hi | hi <;> rw [hi]
          · have e0 : (![(2 * Real.sqrt 3) • axis0 m hm, -Real.sqrt 3 • axis0 m hm + (3:ℝ) • axis1 m hm,
                -Real.sqrt 3 • axis0 m hm - (3:ℝ) • axis1 m hm] (0 : Fin 3))
                = (2 * Real.sqrt 3) • axis0 m hm := rfl
            rw [e0, map_smul, hFfix0]
          · have e1 : (![(2 * Real.sqrt 3) • axis0 m hm, -Real.sqrt 3 • axis0 m hm + (3:ℝ) • axis1 m hm,
                -Real.sqrt 3 • axis0 m hm - (3:ℝ) • axis1 m hm] (1 : Fin 3))
                = -Real.sqrt 3 • axis0 m hm + (3:ℝ) • axis1 m hm := rfl
            rw [e1, map_add, map_smul, map_smul, hFfix0, hFfix1]
          · have e2 : (![(2 * Real.sqrt 3) • axis0 m hm, -Real.sqrt 3 • axis0 m hm + (3:ℝ) • axis1 m hm,
                -Real.sqrt 3 • axis0 m hm - (3:ℝ) • axis1 m hm] (2 : Fin 3))
                = -Real.sqrt 3 • axis0 m hm - (3:ℝ) • axis1 m hm := rfl
            rw [e2, map_sub, map_smul, map_smul, hFfix0, hFfix1]
        show R1 ((sectorScores m hm).ofLp i) = _ • z i
        rw [hR1def]
        simp only [LinearIsometryEquiv.trans_apply]
        rw [hFs]
        exact hscore i
      · have hdettrans : LinearMap.det (R1.toLinearEquiv : Space m →ₗ[ℝ] Space m)
            = LinearMap.det (F.toLinearEquiv : Space m →ₗ[ℝ] Space m) *
              LinearMap.det (R0.toLinearEquiv : Space m →ₗ[ℝ] Space m) := by
          rw [hR1def]
          show LinearMap.det ((F.trans R0).toLinearEquiv : Space m →ₗ[ℝ] Space m) = _
          have h1 : ((F.trans R0).toLinearEquiv : Space m →ₗ[ℝ] Space m)
              = (R0.toLinearEquiv : Space m →ₗ[ℝ] Space m) ∘ₗ
                (F.toLinearEquiv : Space m →ₗ[ℝ] Space m) := rfl
          rw [h1, LinearMap.det_comp, mul_comm]
        rw [hdettrans, hFdet, hd]
        norm_num

end Bridge612

namespace Bridge612

open scoped RealInnerProductSpace
open MeasureTheory

/-- Closed-cell transport under a linear isometry equiv. -/
theorem closedCell_image {m : ℕ} (R : Space m ≃ₗᵢ[ℝ] Space m) (s z : Fin 3 → Space m)
    (lam : ℝ) (hlam : 0 < lam) (hR : ∀ i, R (s i) = lam • z i) (i : Fin 3) :
    R '' closedCell s i = closedCell z i := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    intro j
    have key : ∀ l : Fin 3, ⟪s l, x⟫ = lam * ⟪z l, R x⟫ := by
      intro l
      have e : ⟪R (s l), R x⟫ = lam * ⟪z l, R x⟫ := by
        rw [hR l, inner_smul_left]; simp [mul_comm]
      rwa [R.inner_map_map] at e
    have hxj := hx j
    rw [key j, key i] at hxj
    calc ⟪z j, R x⟫ = lam⁻¹ * (lam * ⟪z j, R x⟫) := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hlam), one_mul]
      _ ≤ lam⁻¹ * (lam * ⟪z i, R x⟫) :=
          mul_le_mul_of_nonneg_left hxj (inv_pos.mpr hlam).le
      _ = ⟪z i, R x⟫ := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hlam), one_mul]
  · intro hy
    refine ⟨R.symm y, ?_, by simp⟩
    intro j
    have key : ∀ l : Fin 3, ⟪s l, R.symm y⟫ = lam * ⟪z l, y⟫ := by
      intro l
      have e2 : ⟪s l, R.symm y⟫ = ⟪R (s l), y⟫ := by
        rw [← R.inner_map_map (s l) (R.symm y)]; simp
      rw [e2, hR l, inner_smul_left]
      simp only [RCLike.conj_to_real, mul_comm lam]
    rw [key j, key i]
    exact mul_le_mul_of_nonneg_left (hy j) hlam.le

end Bridge612

namespace Bridge612

open scoped RealInnerProductSpace
open MeasureTheory Set Filter

/-- Reindexing a partition by an equiv preserves IsPartition and value. -/
theorem isPartition_comp_equiv {n a b : ℕ} (e : Fin a ≃ Fin b) {A : Fin b → Set (Space n)}
    (hA : IsPartition A) : IsPartition (fun j => A (e j)) := by
  refine ⟨fun j => hA.1 (e j), ?_⟩
  filter_upwards [hA.2] with x hx
  obtain ⟨i, hi, hu⟩ := hx
  refine ⟨e.symm i, by simpa using hi, fun j hj => ?_⟩
  apply e.injective
  have h1 : e (e.symm i) = i := Equiv.apply_symm_apply e i
  rw [h1]
  exact hu (e j) (by simpa using hj)

theorem value_comp_equiv {n a b : ℕ} (e : Fin a ≃ Fin b) (A : Fin b → Set (Space n)) :
    value (fun j => A (e j)) = value A := by
  unfold value
  exact Equiv.sum_comp e (fun i => ‖centroid (A i)‖^2)

/-- Four active cells are impossible: standalone lemma so `subst` on `k = 4` works. -/
theorem four_impossible_aux (k : ℕ) (hk : k = 4) (B : Fin k → Set (Space (k - 1)))
    (hBpart : IsPartition B) (hBpos : ∀ i, 0 < gaussian (k - 1) (B i))
    (hBmax : HeilmanPropeller.MaximizesAmong k B)
    (hBval : value B = 9 / (8 * Real.pi)) : False := by
  subst hk
  obtain ⟨hsumB, hnegB, hfinB, hcritB, hk2B, B2, hB2max, hB2pos, hB2val⟩ :=
    (HeilmanPropeller.lemma_2_1 3 4 (by norm_num) (by norm_num)).2 4 B hBmax hBpos
  have hlt : value B < 9 / (8 * Real.pi) :=
    HeilmanPropeller.case_k4_strict B hBpart hBpos hcritB hfinB
  linarith

/-- Main assembly: equality classification from the platform lemmas. -/

theorem castFin_val (m N : ℕ) (h : m = N) (x : Fin m) : (cast (congrArg Fin h) x).val = x.val := by
  subst h
  rfl

theorem solution_aux (n N : ℕ) (A : Fin N → Set (Space n)) (hA : IsPartition A)
    (hF : value A = 9 / (8 * Real.pi)) :
    2 ≤ n ∧ 3 ≤ N ∧ ∃ (R : Space n ≃ₗᵢ[ℝ] Space n) (σ : Equiv.Perm (Fin N)),
      LinearMap.det (R.toLinearEquiv : Space n →ₗ[ℝ] Space n) = 1 ∧
      ∀ i, A (σ i) =ᵐ[gaussian n] R '' propeller n N i := by
  classical
  -- n = 0 impossible: Space 0 is subsingleton, value = 0
  have hn0 : n ≠ 0 := by
    intro hn
    subst hn
    have hval : value A = 0 := by
      unfold value centroid
      apply Finset.sum_eq_zero
      intro i _
      have : (∫ x in A i, x ∂gaussian 0) = 0 := by
        have h0 : ∀ x : Space 0, x = 0 := fun x => Subsingleton.elim x 0
        simp [h0]
      rw [this]; simp
    rw [hF] at hval
    have : (0:ℝ) < 9 / (8 * Real.pi) := by positivity
    linarith
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  -- active finset
  set S : Finset (Fin N) := Finset.univ.filter (fun i => gaussian n (A i) ≠ 0) with hSdef
  set k : ℕ := S.card with hkdef
  have hk_le : k ≤ N := by
    rw [hkdef, hSdef]
    calc (Finset.univ.filter _).card ≤ Finset.univ.card := Finset.card_filter_le _ _
      _ = N := by simp
  -- active subpartition
  set e : Fin k → Fin N := fun j => S.orderEmbOfFin rfl j with hedef
  have he_inj : Function.Injective e := (S.orderEmbOfFin rfl).injective
  have he_mem : ∀ j, e j ∈ S := fun j => Finset.orderEmbOfFin_mem S rfl j
  have he_range : Finset.univ.image e = S := Finset.image_orderEmbOfFin_univ (s := S) rfl
  set A' : Fin k → Set (Space n) := fun j => A (e j) with hA'def
  have hA'pos : ∀ j, 0 < gaussian n (A' j) := by
    intro j
    have hm := he_mem j
    rw [hSdef] at hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact pos_iff_ne_zero.mpr hm
  have hnullc : ∀ i, i ∉ S → centroid (A i) = 0 := by
    intro i hi
    rw [hSdef] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact centroid_eq_zero_of_null hi
  have hvalue' : value A' = value A := by
    show (∑ j, ‖centroid (A (e j))‖^2) = ∑ i, ‖centroid (A i)‖^2
    rw [← Finset.sum_image (s := Finset.univ) (f := fun i => ‖centroid (A i)‖^2)
      (g := e) (fun a _ b _ hab => he_inj hab)]
    rw [he_range]
    rw [Finset.sum_subset (Finset.subset_univ S) (fun i _ hiS => by
      have hiS' : i ∉ S := hiS
      rw [hnullc i hiS']; simp)]
  have hA'part : IsPartition A' := by
    refine ⟨fun j => hA.1 (e j), ?_⟩
    have hnull : ∀ᵐ x ∂gaussian n, ∀ i ∉ S, x ∉ A i := by
      rw [ae_all_iff]
      intro i
      by_cases hi : i ∈ S
      · exact Filter.Eventually.of_forall fun x hxi => absurd hi hxi
      · have hmeas : gaussian n (A i) = 0 := by
          have : i ∉ S := hi
          rw [hSdef] at this
          simpa using this
        have : ∀ᵐ x ∂gaussian n, x ∉ A i := by
          rw [ae_iff]
          simpa using hmeas
        filter_upwards [this] with x hx _
        exact hx
    filter_upwards [hA.2, hnull] with x hx hnx
    obtain ⟨i, hi, huniq⟩ := hx
    have hiS : i ∈ S := by
      by_contra h
      exact hnx i h hi
    have hiS' : i ∈ Finset.univ.image e := by rw [he_range]; exact hiS
    obtain ⟨j, _, hje⟩ := Finset.mem_image.mp hiS'
    refine ⟨j, by show x ∈ A (e j); rw [hje]; exact hi, ?_⟩
    intro l hl
    apply he_inj
    exact (huniq (e l) (by simpa [hA'def] using hl)).trans hje.symm
  -- Optimal / MaximizesAmong for A'
  have hmaxA' : HeilmanPropeller.MaximizesAmong N A' := by
    refine ⟨hA'part, hk_le, ?_⟩
    intro B hB
    by_cases hNposs : 0 < N
    · have hle := value_le_univ hnpos hNposs B hB
      rw [hvalue', hF]
      exact hle
    · have hN0 : N = 0 := by omega
      subst hN0
      have hk0 : k = 0 := by omega
      have : value A' = 0 := by
        unfold value
        apply Finset.sum_eq_zero
        intro j _
        exfalso; have hj := j.isLt; omega
      rw [hvalue'] at this
      rw [hF] at this
      have : (0:ℝ) < 9 / (8 * Real.pi) := by positivity
      linarith
  have hOptA' : Optimal A' := by
    refine ⟨hA'part, ?_⟩
    intro B hB
    by_cases hkpos : 0 < k
    · by_cases hNposs : 0 < n
      · have hle := value_le_univ hnpos hkpos B hB
        rw [hvalue', hF]; exact hle
      · omega
    · have hk0 : k = 0 := by omega
      have hv0 : value A' = 0 := by
        unfold value
        apply Finset.sum_eq_zero
        intro j _
        exfalso; have hj := j.isLt; omega
      rw [hvalue', hF] at hv0
      have : (0:ℝ) < 9 / (8 * Real.pi) := by positivity
      linarith
  -- k ≥ 2 via lemma_2_1 (needs N ≥ 2 first: from value)
  have hN2 : 2 ≤ N := by
    by_contra hlt
    have hk01 : k ≤ 1 := le_trans hk_le (by omega)
    by_cases hk1 : k = 1
    · have hsum := sum_centroid_eq_zero hA'part
      set j0 : Fin k := ⟨0, by omega⟩ with hj0
      have hsingle : ∀ j : Fin k, j = j0 := by
        intro j
        apply Fin.ext
        have hj := j.isLt
        omega
      have hz : centroid (A' j0) = 0 := by
        have h := Finset.sum_eq_single j0 (s := Finset.univ) (f := fun i => centroid (A' i))
          (fun b _ hb => absurd (hsingle b) hb) (by simp)
        rw [h] at hsum
        exact hsum
      have hv0 : value A' = 0 := by
        unfold value
        rw [Finset.sum_eq_single j0 (fun b _ hb => absurd (hsingle b) hb) (by simp), hz]
        simp
      rw [hvalue', hF] at hv0
      have : (0:ℝ) < 9 / (8 * Real.pi) := by positivity
      linarith
    · have hk0 : k = 0 := by omega
      have hv0 : value A' = 0 := by
        unfold value
        apply Finset.sum_eq_zero
        intro j _
        exfalso; have hj := j.isLt; omega
      rw [hvalue', hF] at hv0
      have : (0:ℝ) < 9 / (8 * Real.pi) := by positivity
      linarith
  obtain ⟨h21_ex, h21⟩ := HeilmanPropeller.lemma_2_1 n N hnpos hN2
  obtain ⟨hsumz, hnegpair, hfinrank, hcrit, hk2, B, hBmax, hBpos, hBval⟩ :=
    h21 k A' hmaxA' hA'pos
  -- eliminate k ≠ 3
  have hk3 : k = 3 := by
    by_contra hkne
    have hkle4 : k ≤ 4 := by
      have hAch : HeilmanPropeller.AchievesCk B := by
        refine ⟨hBmax.1, ?_⟩
        intro m D hD
        by_cases hmpos : 0 < m
        · by_cases hkpos : 0 < k
          · have hle := value_le_univ hmpos hkpos D hD
            rw [hBval, hvalue', hF]
            exact hle
          · have hk0 : k = 0 := by omega
            have hv0 : value B = 0 := by
              unfold value
              apply Finset.sum_eq_zero
              intro j _
              exfalso; have hj := j.isLt; omega
            rw [hBval, hvalue', hF] at hv0
            have : (0:ℝ) < 9 / (8 * Real.pi) := by positivity
            linarith
        · have hm0 : m = 0 := by omega
          subst hm0
          have hv0 : value D = 0 := by
            unfold value centroid
            apply Finset.sum_eq_zero
            intro i _
            have h0 : (∫ x in D i, x ∂gaussian 0) = 0 := by
              have hh : ∀ x : Space 0, x = 0 := fun x => Subsingleton.elim x 0
              simp [hh]
            rw [h0]; simp
          rw [hv0, hBval, hvalue', hF]
          have : (0:ℝ) ≤ 9 / (8 * Real.pi) := by positivity
          exact this
      exact HeilmanPropeller.lemma_7_1 k B hAch hBpos
    have hk24 : k = 2 ∨ k = 4 := by omega
    rcases hk24 with hk2' | hk4'
    · -- k = 2: case_k2_bound on A' reindexed by Fin.cast
      have hle : value A' ≤ 1 / Real.pi := by
        have e2 : Fin 2 ≃ Fin k := Equiv.cast (by rw [hk2'])
        have hpart2 : IsPartition (fun j => A' (e2 j)) := isPartition_comp_equiv e2 hA'part
        have hle2 := HeilmanPropeller.case_k2_bound n (fun j => A' (e2 j)) hpart2
        rwa [value_comp_equiv e2 A'] at hle2
      rw [hvalue', hF] at hle
      have hpi : (0:ℝ) < Real.pi := Real.pi_pos
      have hlt : (1:ℝ) / Real.pi < 9 / (8 * Real.pi) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    · exact four_impossible_aux k hk4' B hBmax.1 hBpos hBmax (by rw [hBval, hvalue', hF])
  -- k = 3 transport in ℝⁿ
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn01 : n ≤ 1 := by omega
    -- finrank span = k-1 = 2 ≤ n, contradiction if n ≤ 1
    have hfin3 : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => centroid (A' j))) = 2 := by omega
    have hle : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => centroid (A' j))) ≤ n := by
      calc Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => centroid (A' j)))
          ≤ Module.finrank ℝ (Space n) :=
            Submodule.finrank_le (Submodule.span ℝ (Set.range fun j => centroid (A' j)))
        _ = n := finrank_euclideanSpace_fin
    omega
  have hN3 : 3 ≤ N := by omega
  -- equilateral moments for A' (Fin 3 after cast)
  have e3 : Fin 3 ≃ Fin k := Equiv.cast (by rw [hk3])
  set A3 : Fin 3 → Set (Space n) := fun j => A' (e3 j) with hA3def
  have hA3part : IsPartition A3 := isPartition_comp_equiv e3 hA'part
  have hA3val : value A3 = 9 / (8 * Real.pi) := by
    rw [hA3def, value_comp_equiv e3 A', hvalue', hF]
  have hOptA3 : Optimal A3 := by
    refine ⟨hA3part, ?_⟩
    intro C hC
    have hle := value_le_univ hnpos (by norm_num : (0:ℕ) < 3) C hC
    rw [hA3val]; exact hle
  obtain ⟨hg0, hg1, hg01, hg02, hg12⟩ := equilateral_of_eq A3 hA3part hA3val hOptA3
  -- centroid z for A3, sum zero, Gram in inner form
  have hsumA3 : centroid (A3 0) + centroid (A3 1) + centroid (A3 2) = 0 := by
    have h := sum_centroid_eq_zero hA3part
    simpa [Fin.sum_univ_three] using h
  have hz0ne : centroid (A3 0) ≠ 0 := by
    intro hz
    have h1z : centroid (A3 1) = 0 := by
      have : ‖centroid (A3 1)‖ = 0 := by
        have hsq : ‖centroid (A3 1)‖^2 = 0 := by rw [← hg0, hz]; simp
        exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp hsq
      exact norm_eq_zero.mp this
    have h2z : centroid (A3 2) = 0 := by
      have : ‖centroid (A3 2)‖ = 0 := by
        have hsq : ‖centroid (A3 2)‖^2 = 0 := by rw [← hg1, hz]; simp
        exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp hsq
      exact norm_eq_zero.mp this
    have hv0 : value A3 = 0 := by
      unfold value
      rw [Fin.sum_univ_three]
      simp [hz, h1z, h2z]
    rw [hA3val] at hv0
    have : (0:ℝ) < 9 / (8 * Real.pi) := by positivity
    linarith
  -- Gram in inner-product form for exists_rot_z
  have hgram : ⟪centroid (A3 0), centroid (A3 0)⟫ = ⟪centroid (A3 1), centroid (A3 1)⟫ ∧
      ⟪centroid (A3 0), centroid (A3 0)⟫ = ⟪centroid (A3 2), centroid (A3 2)⟫ ∧
      ⟪centroid (A3 0), centroid (A3 1)⟫ = -(1/2) * ⟪centroid (A3 0), centroid (A3 0)⟫ ∧
      ⟪centroid (A3 0), centroid (A3 2)⟫ = -(1/2) * ⟪centroid (A3 0), centroid (A3 0)⟫ ∧
      ⟪centroid (A3 1), centroid (A3 2)⟫ = -(1/2) * ⟪centroid (A3 0), centroid (A3 0)⟫ ∧
      centroid (A3 0) + centroid (A3 1) + centroid (A3 2) = 0 ∧ centroid (A3 0) ≠ 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hsumA3, hz0ne⟩ <;>
      simp only [real_inner_self_eq_norm_sq] <;>
      [exact hg0; exact hg1; exact hg01; exact hg02; exact hg12]
  obtain ⟨R, τ, hRmap, hRdet⟩ := exists_rot_z hn2 (fun j => centroid (A3 j)) hgram
  -- A3 i =ᵐ closedCell (centroids) i from lemma_2_1 crit for A' transported by e3
  have hA3crit : ∀ i, A3 i =ᵐ[gaussian n] closedCell (fun j => centroid (A3 j)) i := by
    intro i
    have h := h21 k A' hmaxA' hA'pos
    -- hcrit component: from earlier obtain, hcrit : ∀ i, A' i =ᵐ closedCell (fun j⟦k⟧ => centroid (A' j)) i
    have hc := hcrit (e3 i)
    -- centroid (A3 j) = centroid (A' (e3 j)); closedCell transport along e3 reindexing:
    -- closedCell (fun j => centroid (A3 j)) i = closedCell (fun j => centroid (A' j)) (e3 i) as sets (∀ over all indices, e3 bijective)
    have hset : closedCell (fun j => centroid (A3 j)) i =
        closedCell (fun j => centroid (A' j)) (e3 i) := by
      ext x
      constructor
      · intro hx j
        have h := hx (e3.symm j)
        have e1 : e3 (e3.symm j) = j := Equiv.apply_symm_apply e3 j
        simp only [hA3def] at h
        rw [e1] at h
        exact h
      · intro hx j
        have h := hx (e3 j)
        simp only [hA3def] at h ⊢
        exact h
    rw [hset]
    exact hc
  -- A3 (τ i) =ᵐ R '' propeller n 3 i
  have hA3R : ∀ i, A3 (τ i) =ᵐ[gaussian n] R '' propeller n 3 i := by
    intro i
    rw [← sectorScores_closed' n hn2 i]
    have himg : R '' closedCell (sectorScores n hn2).ofLp i =
        closedCell (fun j => centroid (A3 (τ j))) i :=
      closedCell_image R (sectorScores n hn2).ofLp (fun j => centroid (A3 (τ j)))
        ((Real.sqrt 12) / ‖centroid (A3 0)‖) (by positivity) (fun j => hRmap j) i
    have hset : closedCell (fun j => centroid (A3 (τ j))) i =
        closedCell (fun j => centroid (A3 j)) (τ i) := by
      ext x
      constructor
      · intro hx j
        have h := hx (τ.symm j)
        simp only [Equiv.apply_symm_apply] at h
        exact h
      · intro hx j
        have h := hx (τ j)
        exact h
    rw [himg, hset]
    exact hA3crit (τ i)
  -- Padding: embeddings Fin 3 → Fin N (active, via e∘e3∘τ) and Fin (N-3) → Fin N (null complement)
  have hN3' : 3 ≤ N := hN3
  set eN3 : Fin 3 → Fin N := fun j => e (e3 j) with heN3def
  have heN3_inj : Function.Injective eN3 := he_inj.comp e3.injective
  have himage_eN3 : Finset.univ.image eN3 = S := by
    rw [heN3def]
    have hcomp : Finset.univ.image (fun j => e (e3 j)) = Finset.univ.image e := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨e3 j, rfl⟩
      · rintro ⟨j, rfl⟩; exact ⟨e3.symm j, by simp⟩
    rw [hcomp, he_range]
  -- complement embedding via orderEmbOfFin on Sᶜ
  set Sc : Finset (Fin N) := Finset.univ.filter (fun i => i ∉ S) with hScdef
  have hSc_card : Sc.card = N - 3 := by
    have hScard : S.card = 3 := by rw [← hkdef, hk3]
    have hcompl : S ∪ Sc = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hi : i ∈ S
      · exact Or.inl hi
      · right
        simp [hScdef, hi]
    have hdisj : Disjoint S Sc := by
      rw [Finset.disjoint_left]
      intro i hiS hiSc
      simp [hScdef] at hiSc
      exact hiSc hiS
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hcompl, Finset.card_univ, Fintype.card_fin, hScard] at hcard
    omega
  set eC : Fin (N - 3) → Fin N := fun j => Sc.orderEmbOfFin hSc_card j with heCdef
  have heC_inj : Function.Injective eC := (Sc.orderEmbOfFin hSc_card).injective
  have heC_mem : ∀ j, eC j ∈ Sc := fun j => Finset.orderEmbOfFin_mem Sc hSc_card j
  have hdisj_img : Disjoint (Finset.univ.image eN3) (Finset.univ.image eC) := by
    rw [himage_eN3, Finset.disjoint_left]
    intro i hiS hiC
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hiC
    have hmem : eC j ∈ Sc := heC_mem j
    rw [hj] at hmem
    simp [hScdef] at hmem
    exact hmem hiS
  -- Glued map Fin N → Fin N: split Fin N = Fin 3 ⊕ Fin (N-3) via finSumFinEquiv.symm
  set add3 : Fin (3 + (N - 3)) ≃ Fin N := Equiv.cast (congrArg Fin (by have h3 : 3 ≤ N := hN3; omega))
  set glue : Fin N → Fin N := fun i =>
    match finSumFinEquiv.symm (add3.symm i) with
    | Sum.inl j => e (e3 (τ j))
    | Sum.inr j => eC j with hgluedef
  have hglue_inl : ∀ j : Fin 3, glue (add3 (finSumFinEquiv (Sum.inl j))) = e (e3 (τ j)) := by
    intro j
    rw [hgluedef]
    have h1 : add3.symm (add3 (finSumFinEquiv (Sum.inl j))) = finSumFinEquiv (Sum.inl j) :=
      Equiv.symm_apply_apply _ _
    simp only [h1]
    simp
  have hglue_inr : ∀ j : Fin (N - 3), glue (add3 (finSumFinEquiv (Sum.inr j))) = eC j := by
    intro j
    rw [hgluedef]
    have h1 : add3.symm (add3 (finSumFinEquiv (Sum.inr j))) = finSumFinEquiv (Sum.inr j) :=
      Equiv.symm_apply_apply _ _
    simp only [h1]
    simp
  have hglue_inj : Function.Injective glue := by
    intro a b hab
    have decomp : ∀ i : Fin N, (∃ j : Fin 3, i = add3 (finSumFinEquiv (Sum.inl j))) ∨
        (∃ j : Fin (N - 3), i = add3 (finSumFinEquiv (Sum.inr j))) := by
      intro i
      have h := finSumFinEquiv.symm (add3.symm i)
      match h' : finSumFinEquiv.symm (add3.symm i) with
      | Sum.inl j =>
        refine Or.inl ⟨j, ?_⟩
        have h3 : i = add3 (finSumFinEquiv (Sum.inl j)) := by
          have h2 : add3.symm i = finSumFinEquiv (Sum.inl j) := by
            rw [← h']
            simp
          rw [← h2]; simp
        exact h3
      | Sum.inr j =>
        refine Or.inr ⟨j, ?_⟩
        have h3 : i = add3 (finSumFinEquiv (Sum.inr j)) := by
          have h2 : add3.symm i = finSumFinEquiv (Sum.inr j) := by
            rw [← h']
            simp
          rw [← h2]; simp
        exact h3
    rcases decomp a with ⟨ja, rfl⟩ | ⟨ja, rfl⟩ <;> rcases decomp b with ⟨jb, rfl⟩ | ⟨jb, rfl⟩
    · rw [hglue_inl, hglue_inl] at hab
      have : ja = jb := by
        have h1 : e3 (τ ja) = e3 (τ jb) := he_inj hab
        have h2 : τ ja = τ jb := e3.injective h1
        exact τ.injective h2
      rw [this]
    · rw [hglue_inl, hglue_inr] at hab
      have hmem1 : e (e3 (τ ja)) ∈ Finset.univ.image eN3 := by
        refine Finset.mem_image.mpr ⟨τ ja, Finset.mem_univ _, ?_⟩
        rw [heN3def]
      have hmem2 : eC jb ∈ Finset.univ.image eC := Finset.mem_image.mpr ⟨jb, Finset.mem_univ _, rfl⟩
      rw [hab] at hmem1
      exact (Finset.disjoint_left.mp hdisj_img hmem1 hmem2).elim
    · rw [hglue_inr, hglue_inl] at hab
      have hmem1 : eC ja ∈ Finset.univ.image eC := Finset.mem_image.mpr ⟨ja, Finset.mem_univ _, rfl⟩
      have hmem2 : e (e3 (τ jb)) ∈ Finset.univ.image eN3 := by
        refine Finset.mem_image.mpr ⟨τ jb, Finset.mem_univ _, ?_⟩
        rw [heN3def]
      rw [hab] at hmem1
      exact (Finset.disjoint_left.mp hdisj_img hmem2 hmem1).elim
    · rw [hglue_inr, hglue_inr] at hab
      have : ja = jb := heC_inj hab
      rw [this]
  have hglue_surj : Function.Surjective glue := by
    intro y
    by_cases hy : y ∈ S
    · have hyimg : y ∈ Finset.univ.image eN3 := by rw [himage_eN3]; exact hy
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hyimg
      refine ⟨add3 (finSumFinEquiv (Sum.inl (τ.symm j))), ?_⟩
      rw [hglue_inl]
      have hτ : τ (τ.symm j) = j := Equiv.apply_symm_apply τ j
      rw [hτ]
      rw [heN3def] at hj
      exact hj
    · have hySc : y ∈ Sc := by simp [hScdef, hy]
      have himgC : Finset.univ.image eC = Sc := by
        rw [heCdef]
        exact Finset.image_orderEmbOfFin_univ (s := Sc) hSc_card
      have hyimg : y ∈ Finset.univ.image eC := by rw [himgC]; exact hySc
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hyimg
      exact ⟨add3 (finSumFinEquiv (Sum.inr j)), by rw [hglue_inr]; exact hj⟩
  have hglue_bij : Function.Bijective glue := ⟨hglue_inj, hglue_surj⟩
  refine ⟨hn2, hN3, R, Equiv.ofBijective glue hglue_bij, hRdet, ?_⟩
  intro i
  -- decompose i
  have decomp : (∃ j : Fin 3, i = add3 (finSumFinEquiv (Sum.inl j))) ∨
      (∃ j : Fin (N - 3), i = add3 (finSumFinEquiv (Sum.inr j))) := by
    have h := finSumFinEquiv.symm (add3.symm i)
    match h' : finSumFinEquiv.symm (add3.symm i) with
    | Sum.inl j =>
      refine Or.inl ⟨j, ?_⟩
      have h3 : i = add3 (finSumFinEquiv (Sum.inl j)) := by
        have h2 : add3.symm i = finSumFinEquiv (Sum.inl j) := by
          rw [← h']; simp
        rw [← h2]; simp
      exact h3
    | Sum.inr j =>
      refine Or.inr ⟨j, ?_⟩
      have h3 : i = add3 (finSumFinEquiv (Sum.inr j)) := by
        have h2 : add3.symm i = finSumFinEquiv (Sum.inr j) := by
          rw [← h']; simp
        rw [← h2]; simp
      exact h3
  rcases decomp with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · -- i.val < 3 case: propeller n N i = propeller n 3 j (j = cast i)
    have hσ : Equiv.ofBijective glue hglue_bij (add3 (finSumFinEquiv (Sum.inl j))) = e (e3 (τ j)) := by
      show glue (add3 (finSumFinEquiv (Sum.inl j))) = e (e3 (τ j))
      exact hglue_inl j
    rw [hσ]
    have hprop : propeller n N (add3 (finSumFinEquiv (Sum.inl j))) = propeller n 3 j := by
      unfold propeller
      have hval : (add3 (finSumFinEquiv (Sum.inl j))).val = j.val := by
        have h2 : (add3 (finSumFinEquiv (Sum.inl j))).val = ((finSumFinEquiv (Sum.inl j)) : Fin (3 + (N - 3))).val := by
          simp only [add3, Equiv.cast_apply]
          exact castFin_val _ _ (by omega) _
        rw [h2]
        rfl
      have hval' : (add3 (Fin.castAdd (N - 3) j)).val = j.val := hval
      by_cases hj0 : j.val = 0
      · have hi0 : (add3 (Fin.castAdd (N - 3) j)).val = 0 := hval'.trans hj0
        simp [hi0, hj0]
      · by_cases hj1 : j.val = 1
        · have hi1 : (add3 (Fin.castAdd (N - 3) j)).val = 1 := hval'.trans hj1
          simp [show ¬(add3 (Fin.castAdd (N - 3) j)).val = 0 by omega, hi1, hj0, hj1]
        · have hj2 : j.val = 2 := by have := j.isLt; omega
          have hi2 : (add3 (Fin.castAdd (N - 3) j)).val = 2 := hval'.trans hj2
          simp [show ¬(add3 (Fin.castAdd (N - 3) j)).val = 0 by omega,
            show ¬(add3 (Fin.castAdd (N - 3) j)).val = 1 by omega, hi2, hj0, hj1, hj2]
    rw [hprop]
    -- A (e (e3 (τ j))) = A3 (τ j) =ᵐ R '' propeller n 3 j
    show A (e (e3 (τ j))) =ᵐ[gaussian n] R '' propeller n 3 j
    have hAj : A (e (e3 (τ j))) = A3 (τ j) := rfl
    rw [hAj]
    exact hA3R j
  · -- i.val ≥ 3 case: both sides null
    have hσ : Equiv.ofBijective glue hglue_bij (add3 (finSumFinEquiv (Sum.inr j))) = eC j := by
      show glue (add3 (finSumFinEquiv (Sum.inr j))) = eC j
      exact hglue_inr j
    rw [hσ]
    have hprop : propeller n N (add3 (finSumFinEquiv (Sum.inr j))) = ∅ := by
      unfold propeller
      have hval : (add3 (finSumFinEquiv (Sum.inr j))).val = 3 + j.val := by
        have h2 : (add3 (finSumFinEquiv (Sum.inr j))).val = ((finSumFinEquiv (Sum.inr j)) : Fin (3 + (N - 3))).val := by
          simp only [add3, Equiv.cast_apply]
          exact castFin_val _ _ (by omega) _
        rw [h2]
        rfl
      have hval' : (add3 (Fin.natAdd 3 j)).val = 3 + j.val := hval
      simp [show ¬(add3 (Fin.natAdd 3 j)).val = 0 by omega,
        show ¬(add3 (Fin.natAdd 3 j)).val = 1 by omega,
        show ¬(add3 (Fin.natAdd 3 j)).val = 2 by omega]
    rw [hprop]
    have hnullA : gaussian n (A (eC j)) = 0 := by
      have hmem : eC j ∈ Sc := heC_mem j
      simp [hScdef] at hmem
      have hnotS : eC j ∉ S := hmem
      rw [hSdef] at hnotS
      simpa using hnotS
    have hnullR : R '' (∅ : Set (Space n)) = ∅ := by simp
    rw [hnullR]
    exact ae_eq_empty.mpr hnullA
end Bridge612

theorem solution (n N : ℕ) (A : Fin N → Set (Space n)) (hA : IsPartition A)
    (hF : value A = 9 / (8 * Real.pi)) :
    2 ≤ n ∧ 3 ≤ N ∧ ∃ (R : Space n ≃ₗᵢ[ℝ] Space n) (σ : Equiv.Perm (Fin N)),
      LinearMap.det (R.toLinearEquiv : Space n →ₗ[ℝ] Space n) = 1 ∧
      ∀ i, A (σ i) =ᵐ[gaussian n] R '' propeller n N i :=
  Bridge612.solution_aux n N A hA hF
