-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.haar_column_tensor_moments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:20:49.084672+00:00
-- url     : https://prove2.me/submissions/a719d259-f186-4c3c-8f95-f00185984dbb

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
import Theorems.hex_cb.hex_00.Thm_IncoherentPurity_Adaptive_haar_moments
open MeasureTheory BrickworkPorterThomas.Convergence
namespace BPT_F3
variable {ι : Type} [Fintype ι] [DecidableEq ι]
instance haarSU_prob : IsProbabilityMeasure (haarSU ι) := ⟨Measure.haarMeasure_self⟩
instance haarSU_haar : (haarSU ι).IsHaarMeasure := by unfold haarSU; infer_instance
lemma haarSU_map_mul_right (g : SU ι) : (haarSU ι).map (· * g) = haarSU ι := by
  have : IsProbabilityMeasure ((haarSU ι).map (· * g)) :=
    Measure.isProbabilityMeasure_map (continuous_mul_const g).measurable.aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
lemma integral_mul_right {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SU ι → E) (g : SU ι) : ∫ V, f (V * g) ∂haarSU ι = ∫ V, f V ∂haarSU ι := by
  have hmp : MeasurePreserving (MeasurableEquiv.mulRight g) (haarSU ι) (haarSU ι) :=
    ⟨(MeasurableEquiv.mulRight g).measurable, haarSU_map_mul_right g⟩
  exact hmp.integral_comp' f
instance haarSU_right : (haarSU ι).IsMulRightInvariant := ⟨fun g => haarSU_map_mul_right g⟩
lemma haarSU_map_inv : (haarSU ι).map Inv.inv = haarSU ι := by
  have : Measure.IsHaarMeasure (haarSU ι).inv :=
    { toIsFiniteMeasureOnCompacts := inferInstance, toIsMulLeftInvariant := inferInstance,
      toIsOpenPosMeasure := inferInstance }
  have : IsProbabilityMeasure (haarSU ι).inv := by
    rw [Measure.inv]; exact Measure.isProbabilityMeasure_map continuous_inv.measurable.aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure (haarSU ι).inv (haarSU ι)
lemma integral_inv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SU ι → E) : ∫ V, f V⁻¹ ∂haarSU ι = ∫ V, f V ∂haarSU ι := by
  have hmp : MeasurePreserving (MeasurableEquiv.inv (SU ι)) (haarSU ι) (haarSU ι) :=
    ⟨(MeasurableEquiv.inv (SU ι)).measurable, haarSU_map_inv⟩
  exact hmp.integral_comp' f
lemma exists_unitary_col (u : ι → ℂ) (hu : ∑ y, ‖u y‖ ^ 2 = 1) (i0 : ι) :
    ∃ W : Matrix ι ι ℂ, W ∈ Matrix.unitaryGroup ι ℂ ∧ ‖W.det‖ = 1 ∧
      W.mulVec (Pi.single i0 1) = u := by
  classical
  let v : ι → EuclideanSpace ℂ ι := fun _ => WithLp.toLp 2 u
  have hv : Orthonormal ℂ (({i0} : Set ι).restrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim _ _
    simp only [hij, if_true]
    have hn : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ ι)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [hu]
    change inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ ι) (WithLp.toLp 2 u) = 1
    rw [inner_self_eq_norm_sq_to_K, hn]; simp
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨(EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b,
    (EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary b, ?_, ?_⟩
  · rw [← Module.Basis.det_apply]; exact OrthonormalBasis.det_to_matrix_orthonormalBasis _ _
  · rw [Matrix.mulVec_single_one]
    ext y
    simp [Matrix.col, Module.Basis.toMatrix_apply, hb i0 rfl, v]
lemma exists_root (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) (hn : 0 < n) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ c ^ n = z := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  refine ⟨Complex.exp (Complex.log z / n), ?_, ?_⟩
  · rw [Complex.norm_exp, Complex.div_natCast_re, Complex.log_re, hz]; simp
  · rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hn.ne'), Complex.exp_log hz0]
lemma col_indep_single {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (ι → ℂ) → E) (hf : ∀ c : ℂ, ‖c‖ = 1 → ∀ v, f (c • v) = f v)
    (u : ι → ℂ) (hu : ∑ y, ‖u y‖ ^ 2 = 1) (i0 : ι) :
    ∫ V, f (Matrix.mulVec V.val u) ∂haarSU ι =
      ∫ V, f (Matrix.mulVec V.val (Pi.single i0 1)) ∂haarSU ι := by
  obtain ⟨W, hW, hWd, hWu⟩ := exists_unitary_col u hu i0
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i0⟩
  obtain ⟨c, hc, hcn⟩ := exists_root W.det hWd _ hn
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  have hmem : c⁻¹ • W ∈ SU ι := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff'] at hW ⊢
      rw [star_smul, smul_mul_smul_comm, hW]
      have : star c⁻¹ * c⁻¹ = 1 := by
        rw [star_inv₀, ← mul_inv, Complex.star_def, Complex.conj_mul', hc]; simp
      rw [this, one_smul]
    · rw [Matrix.det_smul, inv_pow, hcn, inv_mul_cancel₀]
      intro h; simp [h] at hWd
  let W₁ : SU ι := ⟨c⁻¹ • W, hmem⟩
  have key : ∀ V : SU ι, Matrix.mulVec V.val u =
      c • Matrix.mulVec (V * W₁).val (Pi.single i0 1) := by
    intro V
    rw [← hWu]
    show _ = c • Matrix.mulVec (V.val * (c⁻¹ • W)) (Pi.single i0 1)
    rw [Matrix.mul_smul, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hc0, one_smul,
      Matrix.mulVec_mulVec]
  simp_rw [key, hf c hc]
  exact integral_mul_right (fun V => f (Matrix.mulVec V.val (Pi.single i0 1))) W₁
lemma col_indep {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (ι → ℂ) → E) (hf : ∀ c : ℂ, ‖c‖ = 1 → ∀ v, f (c • v) = f v)
    (u u' : ι → ℂ) (hu : ∑ y, ‖u y‖ ^ 2 = 1) (hu' : ∑ y, ‖u' y‖ ^ 2 = 1) :
    ∫ V, f (Matrix.mulVec V.val u) ∂haarSU ι = ∫ V, f (Matrix.mulVec V.val u') ∂haarSU ι := by
  have : Nonempty ι := by
    by_contra h; rw [not_nonempty_iff] at h; simp at hu
  obtain ⟨i0⟩ := this
  rw [col_indep_single f hf u hu i0, col_indep_single f hf u' hu' i0]
section U
open IncoherentPurity.Adaptive
instance matSC (κ : Type) [Fintype κ] : SecondCountableTopology (Matrix κ κ ℂ) :=
  inferInstanceAs (SecondCountableTopology (κ → κ → ℂ))
instance suSC : SecondCountableTopology (SU ι) :=
  TopologicalSpace.Subtype.secondCountableTopology _
instance unitarySC (d : ℕ) : SecondCountableTopology (Unitary d) :=
  TopologicalSpace.Subtype.secondCountableTopology _
open scoped Matrix.Norms.Elementwise in
instance unitaryCompact (d : ℕ) : CompactSpace (Unitary d) := by
  have hc : IsClosed (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) :=
    isClosed_unitary
  have hb : Bornology.IsBounded (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) := by
    refine (Metric.isBounded_closedBall (x := (0 : Matrix (Fin d) (Fin d) ℂ)) (r := 1)).subset ?_
    intro U hU
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact entrywise_sup_norm_bound_of_unitary hU
  exact isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded hc hb)
noncomputable def haarU (d : ℕ) : Measure (Unitary d) :=
  Measure.haarMeasure (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts (Unitary d))
instance haarU_prob (d : ℕ) : IsProbabilityMeasure (haarU d) := ⟨Measure.haarMeasure_self⟩
instance haarU_haar (d : ℕ) : (haarU d).IsHaarMeasure := by unfold haarU; infer_instance
noncomputable def HB (d : ℕ) : HaarBasis d :=
  ⟨haarU d, inferInstance, fun U => map_mul_left_eq_self (haarU d) U⟩
lemma col_norm {κ : Type} [Fintype κ] [DecidableEq κ] (U : Matrix κ κ ℂ)
    (hU : U ∈ Matrix.unitaryGroup κ ℂ) (j : κ) : ∑ i, ‖U i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) j) j
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.star_apply] at h
  apply Complex.ofReal_injective
  push_cast
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.conj_mul']; rfl
lemma reindex_mem {d : ℕ} (e : ι ≃ Fin d) (V : SU ι) :
    Matrix.reindex e e V.val ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  have h := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1
  rw [Matrix.mem_unitaryGroup_iff', Matrix.reindex_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose, h,
    Matrix.submatrix_one_equiv]
lemma avg {d : ℕ} (hd : 0 < d) (e : ι ≃ Fin d) (F : (Fin d → ℂ) → ℂ) (hF : Continuous F)
    (hFp : ∀ c : ℂ, ‖c‖ = 1 → ∀ v, F (c • v) = F v)
    (u : ι → ℂ) (hu : ∑ y, ‖u y‖ ^ 2 = 1) :
    ∫ U, F (fun i => U.val i ⟨0, hd⟩) ∂haarU d =
      ∫ V, F ((Matrix.mulVec V.val u) ∘ e.symm) ∂haarSU ι := by
  let col : Unitary d → (Fin d → ℂ) := fun U i => U.val i ⟨0, hd⟩
  let g : SU ι → Unitary d := fun V => ⟨Matrix.reindex e e V.val, reindex_mem e V⟩
  let G : SU ι × Unitary d → ℂ := fun p => F ((Matrix.mulVec p.1.val (col p.2 ∘ e)) ∘ e.symm)
  have hcolmul : ∀ V U, col (g V * U) = (Matrix.mulVec V.val (col U ∘ e)) ∘ e.symm := by
    intro V U
    have : col (g V * U) = Matrix.mulVec (Matrix.reindex e e V.val) (col U) := by
      funext i; rfl
    rw [this, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
    rfl
  have step1 : ∀ V : SU ι, ∫ U, F (col U) ∂haarU d = ∫ U, G (V, U) ∂haarU d := by
    intro V
    rw [← integral_mul_left_eq_self (fun U => F (col U)) (g V)]
    simp only [hcolmul, G]
  have hGc : Continuous G := by
    refine hF.comp (continuous_pi fun i => ?_)
    refine (continuous_apply _).comp ?_
    refine Continuous.matrix_mulVec (continuous_subtype_val.comp continuous_fst) ?_
    refine continuous_pi fun y => ?_
    have h2 : Continuous (fun p : SU ι × Unitary d => (p.2 : Matrix (Fin d) (Fin d) ℂ)) :=
      continuous_subtype_val.comp continuous_snd
    exact (continuous_apply (⟨0, hd⟩ : Fin d)).comp ((continuous_apply (e y)).comp h2)
  have hGi : Integrable G ((haarSU ι).prod (haarU d)) :=
    hGc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hunit : ∀ U : Unitary d, ∑ y, ‖(col U ∘ e) y‖ ^ 2 = 1 := by
    intro U
    simp only [Function.comp, col]
    rw [Equiv.sum_comp e (fun i => ‖U.val i ⟨0, hd⟩‖ ^ 2)]
    exact col_norm U.val U.2 _
  calc ∫ U, F (col U) ∂haarU d = ∫ V, ∫ U, G (V, U) ∂haarU d ∂haarSU ι := by
        simp_rw [← step1]; simp
    _ = ∫ U, ∫ V, G (V, U) ∂haarSU ι ∂haarU d := integral_integral_swap hGi
    _ = ∫ U, ∫ V, F ((Matrix.mulVec V.val u) ∘ e.symm) ∂haarSU ι ∂haarU d := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
        exact col_indep (fun z => F (z ∘ e.symm)) (fun c hc v => hFp c hc _) _ _ (hunit U) hu
    _ = _ := by simp
end U
end BPT_F3
open BPT_F3 IncoherentPurity.Adaptive in
theorem solution (N : ℕ) (u : Bits N → ℂ) (hu : ∑ y, ‖u y‖ ^ 2 = 1)
    (j : ℕ) (x y : Fin j → Bits N) :
    ∫ V, ∏ a, (Matrix.mulVec V.val u) (x a) * star ((Matrix.mulVec V.val u) (y a)) ∂haarSU (Bits N) =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin j) => ∀ a, x a = y (π a)).card : ℂ) /
        ∏ i : Fin j, ((2 : ℂ) ^ N + (i : ℕ)) := by
  classical
  have hcard : Fintype.card (Bits N) = 2 ^ N := by simp
  let e : Bits N ≃ Fin (2 ^ N) := Fintype.equivFinOfCardEq hcard
  have hd : 0 < 2 ^ N := by positivity
  let F : (Fin (2 ^ N) → ℂ) → ℂ := fun v => ∏ a, v (e (x a)) * star (v (e (y a)))
  have hF : Continuous F := by
    refine continuous_finset_prod _ fun a _ => ?_
    exact (continuous_apply _).mul ((continuous_apply _).star)
  have hFp : ∀ c : ℂ, ‖c‖ = 1 → ∀ v, F (c • v) = F v := by
    intro c hc v
    refine Finset.prod_congr rfl fun a _ => ?_
    have hcc : c * star c = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hc]; simp
    simp only [Pi.smul_apply, smul_eq_mul, star_mul']
    calc c * v (e (x a)) * (star c * star (v (e (y a))))
        = (c * star c) * (v (e (x a)) * star (v (e (y a)))) := by ring
      _ = _ := by rw [hcc, one_mul]
  have h1 := avg hd e F hF hFp u hu
  have hL : ∫ V, ∏ a, (Matrix.mulVec V.val u) (x a) * star ((Matrix.mulVec V.val u) (y a))
      ∂haarSU (Bits N) = ∫ V, F ((Matrix.mulVec V.val u) ∘ e.symm) ∂haarSU (Bits N) := by
    simp [F, Function.comp]
  rw [hL, ← h1]
  have hm := congrFun (congrFun (haar_moments hd (HB (2 ^ N)) j).2 (e ∘ x)) (e ∘ y)
  simp only [Matrix.of_apply, pureHaar, dif_pos hd] at hm
  rw [integral_map] at hm
  rotate_left
  · have h2 : Continuous (fun U : Unitary (2 ^ N) => (U : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)) :=
      continuous_subtype_val
    exact (continuous_pi fun i => (continuous_apply (⟨0, hd⟩ : Fin (2 ^ N))).comp
      ((continuous_apply i).comp h2)).aemeasurable
  · exact Continuous.aestronglyMeasurable hF
  have hL2 : ∫ U, F (fun i => U.val i ⟨0, hd⟩) ∂haarU (2 ^ N) =
      ∫ U, tensorPower (outer fun i => U.val i ⟨0, hd⟩) j (e ∘ x) (e ∘ y) ∂(HB (2 ^ N)).law := by
    rfl
  rw [hL2, hm]
  simp only [Matrix.smul_apply, Matrix.sum_apply, permutationOp]
  rw [Finset.sum_boole]
  have hcnt : (Finset.univ.filter fun π : Equiv.Perm (Fin j) => e ∘ x = (e ∘ y) ∘ ⇑π.symm).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin j) => ∀ a, x a = y (π a)).card := by
    refine Finset.card_bij' (fun π _ => π.symm) (fun π _ => π.symm) ?_ ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      intro a
      have := congrFun hπ a
      simpa using this
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      funext a
      simp [hπ a]
    · intro π _; simp
    · intro π _; simp
  rw [hcnt, Complex.real_smul]
  push_cast
  ring
