-- Prove2me | solution 1 for VSPSqrt.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-13T00:03:55.45536+00:00
-- url     : https://prove2.me/submissions/2075c847-41e3-4822-9a09-920454f2d15d

import Mathlib
import Definitions.hex_a3.hex_30.Def_VSPSqrt_Sphere
import Theorems.hex_72.hex_98.Thm_VSPSqrt_lemma_3_4
import Theorems.hex_15.hex_01.Thm_VSPSqrt_lemma_3_2

open MeasureTheory ProbabilityTheory

namespace VSPSqrt.L35Aux

variable {n : ℕ}

instance instProbGaussVec (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance

lemma measurable_symOfRaw' (n : ℕ) : Measurable (symOfRaw n) := by
  unfold symOfRaw
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  split_ifs <;> fun_prop

instance instProbGoe (n : ℕ) : IsProbabilityMeasure (goe n) := by
  unfold goe
  exact Measure.isProbabilityMeasure_map (measurable_symOfRaw' n).aemeasurable

/-- Orthogonal matrices. -/
def IsOrth (U : Mat n) : Prop := U.transpose * U = 1

/-- A matrix acting on `ℝ^n`. -/
noncomputable def mvec (U : Mat n) (v : Vec n) : Vec n := Matrix.toEuclideanLin U v

/-- Orthogonal action on subspaces (trivial for non-orthogonal matrices). -/
noncomputable def actSub (U : Mat n) (H : Submodule ℝ (Vec n)) : Submodule ℝ (Vec n) := by
  classical exact if IsOrth U then H.map (Matrix.toEuclideanLin U) else H

/-- Diagonal action on pairs of vectors (frames). -/
noncomputable def actFr (U : Mat n) (p : Vec n × Vec n) : Vec n × Vec n :=
  (mvec U p.1, mvec U p.2)

/-- The `i`-th standard basis vector (`0` if `i ≥ n`). -/
noncomputable def ee (n i : ℕ) : Vec n :=
  if h : i < n then EuclideanSpace.single (⟨i, h⟩ : Fin n) (1 : ℝ) else 0

/-- The coordinate subspace spanned by the first `m` basis vectors. -/
noncomputable def H0 (n m : ℕ) : Submodule ℝ (Vec n) :=
  Submodule.span ℝ (ee n '' Set.Iio m)

/-- The unit vector `V = dir(P_{x^⊥} z)` (for unit `x`). -/
noncomputable def Vdir (x z : Vec n) : Vec n := direction (z - inner ℝ x z • x)

/-- Fixed-angle smoothing `t x + √(1-t²) V`. -/
noncomputable def smooth (t : ℝ) (x z : Vec n) : Vec n :=
  t • x + Real.sqrt (1 - t ^ 2) • Vdir x z

lemma measurable_direction : Measurable (direction : Vec n → Vec n) := by
  unfold direction; exact measurable_id.norm.inv.smul measurable_id

lemma measurable_Vdir : Measurable (fun p : Vec n × Vec n => Vdir p.1 p.2) := by
  unfold Vdir
  refine measurable_direction.comp ?_
  fun_prop

lemma measurable_smooth (t : ℝ) : Measurable (fun p : Vec n × Vec n => smooth t p.1 p.2) := by
  unfold smooth
  have := measurable_Vdir (n := n)
  fun_prop

/-- `𝔼 ρ^l` with `ρ = |P_{X^⊥} Z|`, `X = dir Z₁`, `Z = Z₂`. -/
noncomputable def rhoMom (n l : ℕ) : ℝ :=
  ∫ q, ‖q.2 - inner ℝ (direction q.1) q.2 • direction q.1‖ ^ l ∂((gaussVec n).prod (gaussVec n))

/-- Coefficients of the smoothing eigenvalue. -/
noncomputable def kap (n m j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * (m.factorial : ℝ) /
    (((m - 2 * j).factorial : ℝ) * 2 ^ j * (j.factorial : ℝ) * rhoMom n (2 * j))

/-- The eigenvalue of the fixed-angle smoothing on degree-`m` harmonics. -/
noncomputable def gfun (n m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m / 2 + 1), kap n m j * t ^ (m - 2 * j) * (1 - t ^ 2) ^ j

end VSPSqrt.L35Aux

namespace VSPSqrt.L35Aux

open MeasureTheory ProbabilityTheory Matrix
variable {n : ℕ}

/-! ## Module A: orthogonal matrices, random orthogonal law, core lemma -/

lemma IsOrth.mul {U R : Mat n} (hU : IsOrth U) (hR : IsOrth R) : IsOrth (U * R) := by
  unfold IsOrth at *
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.transpose, hU,
    Matrix.one_mul, hR]

lemma IsOrth.transpose' {U : Mat n} (hU : IsOrth U) : IsOrth U.transpose := by
  unfold IsOrth at *
  rw [Matrix.transpose_transpose]
  exact mul_eq_one_comm.mp hU

lemma A_mvec_apply (U : Mat n) (v : Vec n) : mvec U v = WithLp.toLp 2 (U *ᵥ WithLp.ofLp v) := rfl

lemma mvec_mul (U R : Mat n) (v : Vec n) : mvec (U * R) v = mvec U (mvec R v) := by
  simp [A_mvec_apply, Matrix.mulVec_mulVec]

lemma IsOrth.inner_mvec {U : Mat n} (hU : IsOrth U) (v w : Vec n) :
    inner ℝ (mvec U v) (mvec U w) = inner ℝ v w := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  change (U *ᵥ w.ofLp) ⬝ᵥ (U *ᵥ v.ofLp) = _
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]

lemma A_norm_mvec {U : Mat n} (hU : IsOrth U) (v : Vec n) : ‖mvec U v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hU.inner_mvec]

/-- The isometry of an orthogonal matrix. -/
noncomputable def orthIso (U : Mat n) (hU : IsOrth U) : Vec n ≃ₗᵢ[ℝ] Vec n :=
  LinearIsometry.toLinearIsometryEquiv
    ((Matrix.toEuclideanLin U).isometryOfInner (fun v w => hU.inner_mvec v w)) rfl

lemma orthIso_apply (U : Mat n) (hU : IsOrth U) (v : Vec n) : orthIso U hU v = mvec U v := rfl

lemma A_ofLp_mvec (U : Mat n) (v : Vec n) (i : Fin n) :
    (mvec U v) i = ∑ j, U i j * v j := rfl

lemma exists_mat_of_iso (L : Vec n ≃ₗᵢ[ℝ] Vec n) : ∃ U : Mat n, IsOrth U ∧ ∀ v, mvec U v = L v := by
  set U : Mat n := (Matrix.toEuclideanLin).symm (L.toLinearEquiv : Vec n →ₗ[ℝ] Vec n) with hUdef
  have hUv : ∀ v, mvec U v = L v := by
    intro v
    unfold mvec
    rw [hUdef, LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨U, ?_, hUv⟩
  have hcol : ∀ i k, U k i = (L (EuclideanSpace.single i 1)) k := by
    intro i k
    rw [← hUv, A_ofLp_mvec]
    simp [PiLp.single_apply]
  unfold IsOrth
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [Matrix.transpose_apply, hcol]
  have := L.inner_map_map (EuclideanSpace.single i (1:ℝ)) (EuclideanSpace.single j 1)
  rw [EuclideanSpace.inner_single_left] at this
  have h2 : inner ℝ (L (EuclideanSpace.single i (1:ℝ))) (L (EuclideanSpace.single j 1)) =
      ∑ k, (L (EuclideanSpace.single i (1:ℝ))) k * (L (EuclideanSpace.single j 1)) k := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  rw [← h2, this]
  simp [PiLp.single_apply]

instance A_borelMat : BorelSpace (Mat n) := inferInstanceAs (BorelSpace (Fin n → Fin n → ℝ))

instance A_secondCountableMat : SecondCountableTopology (Mat n) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))

lemma A_continuous_mvec : Continuous (fun p : Mat n × Vec n => mvec p.1 p.2) := by
  have : (fun p : Mat n × Vec n => mvec p.1 p.2) =
      fun p => WithLp.toLp 2 (p.1 *ᵥ WithLp.ofLp p.2) := rfl
  rw [this]
  refine (PiLp.continuous_toLp 2 _).comp ?_
  exact Continuous.matrix_mulVec continuous_fst ((PiLp.continuous_ofLp 2 _).comp continuous_snd)

lemma measurable_mvec : Measurable (fun p : Mat n × Vec n => mvec p.1 p.2) :=
  A_continuous_mvec.measurable

lemma gaussVec_map_mvec {U : Mat n} (hU : IsOrth U) : (gaussVec n).map (mvec U) = gaussVec n := by
  have : (mvec U : Vec n → Vec n) = orthIso U hU := rfl
  rw [this]; unfold gaussVec; exact stdGaussian_map _

lemma actSub_of_orth {U : Mat n} (hU : IsOrth U) (H : Submodule ℝ (Vec n)) :
    actSub U H = H.map (Matrix.toEuclideanLin U) := by
  unfold actSub; simp [hU]

lemma actSub_mul {U R : Mat n} (hU : IsOrth U) (hR : IsOrth R) (H : Submodule ℝ (Vec n)) :
    actSub (U * R) H = actSub U (actSub R H) := by
  rw [actSub_of_orth (hU.mul hR), actSub_of_orth hU, actSub_of_orth hR, ← Submodule.map_comp]
  congr 1
  ext v : 1
  exact mvec_mul U R v

lemma measurable_actFr : Measurable (fun p : Mat n × (Vec n × Vec n) => actFr p.1 p.2) := by
  have g1 : Measurable (fun p : Mat n × (Vec n × Vec n) => (p.1, p.2.1)) := by fun_prop
  have g2 : Measurable (fun p : Mat n × (Vec n × Vec n) => (p.1, p.2.2)) := by fun_prop
  have h1 := (measurable_mvec (n := n)).comp g1
  have h2 := (measurable_mvec (n := n)).comp g2
  exact h1.prodMk h2

lemma actFr_mul (U R : Mat n) (p : Vec n × Vec n) : actFr (U * R) p = actFr U (actFr R p) := by
  simp [actFr, mvec_mul]

/-- matrix as a continuous linear map -/
noncomputable def A_clm : Mat n →ₗ[ℝ] (Vec n →L[ℝ] Vec n) :=
  (LinearMap.toContinuousLinearMap : (Vec n →ₗ[ℝ] Vec n) ≃ₗ[ℝ] (Vec n →L[ℝ] Vec n)).toLinearMap ∘ₗ
    (Matrix.toEuclideanLin : Mat n ≃ₗ[ℝ] (Vec n →ₗ[ℝ] Vec n)).toLinearMap

lemma A_clm_apply (U : Mat n) (v : Vec n) : A_clm U v = mvec U v := rfl

lemma A_continuous_clm : Continuous (A_clm (n := n)) := LinearMap.continuous_of_finiteDimensional _

lemma A_mvec_transpose_mvec {U : Mat n} (hU : IsOrth U) (v : Vec n) :
    mvec U.transpose (mvec U v) = v := by
  rw [← mvec_mul, hU]; simp [A_mvec_apply]

lemma A_orthIso_symm {U : Mat n} (hU : IsOrth U) (v : Vec n) :
    (orthIso U hU).symm v = mvec U.transpose v := by
  rw [LinearIsometryEquiv.symm_apply_eq, orthIso_apply]
  have := A_mvec_transpose_mvec hU.transpose' v
  rw [Matrix.transpose_transpose] at this
  exact this.symm

lemma A_starProj_actSub {U : Mat n} (hU : IsOrth U) (H : Submodule ℝ (Vec n)) :
    (actSub U H).starProjection = (A_clm U).comp (H.starProjection.comp (A_clm U.transpose)) := by
  have hmap : actSub U H = H.map ((orthIso U hU).toLinearEquiv : Vec n →ₗ[ℝ] Vec n) := by
    rw [actSub_of_orth hU]; rfl
  ext1 x
  rw [hmap, Submodule.starProjection_map_apply, A_orthIso_symm]
  rfl

lemma A_isClosed_orth : IsClosed {U : Mat n | IsOrth U} := by
  unfold IsOrth
  exact isClosed_eq (Continuous.matrix_mul (Continuous.matrix_transpose continuous_id) continuous_id)
    continuous_const

lemma A_measurableSet_orth : MeasurableSet {U : Mat n | IsOrth U} :=
  (A_isClosed_orth (n := n)).measurableSet

/-- conjugation of an operator by a matrix -/
noncomputable def A_conj (q : Mat n × (Vec n →L[ℝ] Vec n)) : Vec n →L[ℝ] Vec n :=
  (A_clm q.1).comp (q.2.comp (A_clm q.1.transpose))

lemma A_continuous_conj : Continuous (A_conj (n := n)) := by
  have h1 : Continuous (fun q : Mat n × (Vec n →L[ℝ] Vec n) => A_clm q.1) :=
    A_continuous_clm.comp continuous_fst
  have h2 : Continuous (fun q : Mat n × (Vec n →L[ℝ] Vec n) => A_clm q.1.transpose) :=
    A_continuous_clm.comp (Continuous.matrix_transpose continuous_fst)
  exact h1.clm_comp (continuous_snd.clm_comp h2)

/-- the projection map -/
noncomputable def A_sp (H : Submodule ℝ (Vec n)) : Vec n →L[ℝ] Vec n := H.starProjection

lemma A_measurable_sp : Measurable (A_sp (n := n)) :=
  comap_measurable _

lemma A_measurable_F : Measurable (fun p : Mat n × Submodule ℝ (Vec n) => A_conj (p.1, A_sp p.2)) := by
  have hm : Measurable (fun p : Mat n × Submodule ℝ (Vec n) => (p.1, A_sp p.2)) :=
    measurable_fst.prodMk (A_measurable_sp.comp measurable_snd)
  exact A_continuous_conj.measurable.comp hm

lemma A_measurable_G : Measurable (fun p : Mat n × Submodule ℝ (Vec n) => A_sp p.2) :=
  A_measurable_sp.comp measurable_snd

lemma measurable_actSub :
    Measurable (fun p : Mat n × Submodule ℝ (Vec n) => actSub p.1 p.2) := by
  classical
  have hsp : Measurable (fun p : Mat n × Submodule ℝ (Vec n) => (actSub p.1 p.2).starProjection) := by
    have hSm : MeasurableSet {p : Mat n × Submodule ℝ (Vec n) | IsOrth p.1} :=
      measurable_fst (A_measurableSet_orth (n := n))
    have heq : (fun p : Mat n × Submodule ℝ (Vec n) => (actSub p.1 p.2).starProjection) =
        Set.piecewise {p : Mat n × Submodule ℝ (Vec n) | IsOrth p.1}
          (fun p => A_conj (p.1, A_sp p.2)) (fun p => A_sp p.2) := by
      funext p
      by_cases h : IsOrth p.1
      · rw [Set.piecewise_eq_of_mem _ _ _ (show p ∈ {p : Mat n × Submodule ℝ (Vec n) | IsOrth p.1} from h)]
        exact A_starProj_actSub h p.2
      · rw [Set.piecewise_eq_of_notMem _ _ _ (show p ∉ {p : Mat n × Submodule ℝ (Vec n) | IsOrth p.1} from h)]
        unfold actSub A_sp; simp [h]
    rw [heq]
    exact Measurable.piecewise hSm A_measurable_F A_measurable_G
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap (fun p : Mat n × Submodule ℝ (Vec n) => actSub p.1 p.2)
    (MeasurableSpace.comap (fun H : Submodule ℝ (Vec n) => H.starProjection) (borel _)) ≤ _
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp hsp

/-! ### Gram–Schmidt -/

lemma A_gs_eq (a : Fin n → Vec n) (k : Fin n) :
    InnerProductSpace.gramSchmidt ℝ a k = a k - ∑ i ∈ Finset.Iio k,
      (inner ℝ (InnerProductSpace.gramSchmidt ℝ a i) (a k) /
        (‖InnerProductSpace.gramSchmidt ℝ a i‖ : ℝ) ^ 2) • InnerProductSpace.gramSchmidt ℝ a i := by
  have := InnerProductSpace.gramSchmidt_def'' ℝ a k
  simp only [RCLike.ofReal_real_eq_id, id] at this
  rw [eq_sub_iff_add_eq, ← this]

lemma A_gs_measurable (k : Fin n) :
    Measurable (fun a : Fin n → Vec n => InnerProductSpace.gramSchmidt ℝ a k) := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    have heq : (fun a : Fin n → Vec n => InnerProductSpace.gramSchmidt ℝ a k) = fun a =>
        a k - ∑ i ∈ Finset.Iio k,
          (inner ℝ (InnerProductSpace.gramSchmidt ℝ a i) (a k) /
            (‖InnerProductSpace.gramSchmidt ℝ a i‖ : ℝ) ^ 2) • InnerProductSpace.gramSchmidt ℝ a i := by
      funext a; exact A_gs_eq a k
    rw [heq]
    refine (measurable_pi_apply k).sub (Finset.measurable_sum _ fun i hi => ?_)
    have hi' : i < k := Finset.mem_Iio.mp hi
    have h1 := ih i hi'
    exact (((h1.inner (measurable_pi_apply k)).div (h1.norm.pow_const 2))).smul h1

lemma A_gs_equiv (L : Vec n ≃ₗᵢ[ℝ] Vec n) (a : Fin n → Vec n) (k : Fin n) :
    InnerProductSpace.gramSchmidt ℝ (fun j => L (a j)) k = L (InnerProductSpace.gramSchmidt ℝ a k) := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    rw [A_gs_eq, A_gs_eq a k, map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ih i (Finset.mem_Iio.mp hi), LinearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.norm_map, map_smul]

lemma A_gsN_equiv (L : Vec n ≃ₗᵢ[ℝ] Vec n) (a : Fin n → Vec n) (k : Fin n) :
    InnerProductSpace.gramSchmidtNormed ℝ (fun j => L (a j)) k =
      L (InnerProductSpace.gramSchmidtNormed ℝ a k) := by
  simp only [InnerProductSpace.gramSchmidtNormed, A_gs_equiv, LinearIsometryEquiv.norm_map, map_smul]

lemma A_gsN_measurable (k : Fin n) :
    Measurable (fun a : Fin n → Vec n => InnerProductSpace.gramSchmidtNormed ℝ a k) := by
  unfold InnerProductSpace.gramSchmidtNormed
  have h := A_gs_measurable (n := n) k
  simp only [RCLike.ofReal_real_eq_id, id]
  exact h.norm.inv.smul h

/-! ### a.e. linear independence (copied from Theorem 1.1) -/
lemma A_gaussVec_submodule_eq_zero (W : Submodule ℝ (Vec n)) (hW : W ≠ ⊤) :
    gaussVec n (W : Set (Vec n)) = 0 := by
  have hperp : Wᗮ ≠ ⊥ := by
    rwa [Ne, Submodule.orthogonal_eq_bot_iff]
  obtain ⟨v, hv, hv0⟩ := Submodule.ne_bot_iff _ |>.mp hperp
  set L : StrongDual ℝ (Vec n) := innerSL ℝ v
  have hsub : (W : Set (Vec n)) ⊆ L ⁻¹' {0} := by
    intro g hg
    simp only [Set.mem_preimage, Set.mem_singleton_iff, L, innerSL_apply_apply]
    exact (Submodule.mem_orthogonal' W v).mp hv g hg
  refine measure_mono_null hsub ?_
  have hmap : (gaussVec n).map L = gaussianReal ((gaussVec n)[L]) (Var[L; gaussVec n]).toNNReal := by
    unfold gaussVec; exact IsGaussian.map_eq_gaussianReal L
  have hvar : Var[L; gaussVec n] = ‖v‖ ^ 2 := by
    unfold gaussVec; rw [variance_dual_stdGaussian]; simp [L]
  rw [← Measure.map_apply L.measurable (measurableSet_singleton 0), hmap, hvar]
  have : (‖v‖ ^ 2 : ℝ).toNNReal ≠ 0 := by
    have : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    positivity
  have := nullSingletonClass_gaussianReal (μ := (gaussVec n)[L]) this
  exact measure_singleton 0


lemma A_measurableSet_notLI (k : ℕ) :
    MeasurableSet {G : Fin k → Vec n | ¬ LinearIndependent ℝ G} :=
  (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := Vec n) (ι := Fin k)).measurableSet.compl

lemma A_finrank_vec : Module.finrank ℝ (Vec n) = n := finrank_euclideanSpace_fin

lemma A_span_ne_top_of_lt {k : ℕ} (hk : k < n) (g : Fin k → Vec n) (hg : LinearIndependent ℝ g) :
    Submodule.span ℝ (Set.range g) ≠ ⊤ := by
  intro h
  have h1 := finrank_span_eq_card hg
  rw [h, finrank_top, A_finrank_vec, Fintype.card_fin] at h1
  omega

lemma A_ae_linearIndependent : ∀ k : ℕ, k ≤ n →
    ∀ᵐ G ∂(Measure.pi fun _ : Fin k => gaussVec n), LinearIndependent ℝ G := by
  intro k
  induction k with
  | zero =>
    intro _
    exact Filter.Eventually.of_forall fun G => linearIndependent_empty_type
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    rw [ae_iff] at ih' ⊢
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Vec n) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussVec n) 0
    set B := {G : Fin (k + 1) → Vec n | ¬ LinearIndependent ℝ G}
    set C := e.symm ⁻¹' B
    have hC : MeasurableSet C := e.symm.measurable (A_measurableSet_notLI (k + 1))
    have hB : B = e ⁻¹' C := by
      simp [C, Set.preimage_preimage]
    rw [hB, hmp.measure_preimage_equiv, Measure.prod_apply_symm hC]
    rw [lintegral_eq_zero_iff']
    · rw [Filter.EventuallyEq, ae_iff] at *
      refine measure_mono_null ?_ ih'
      intro g hg
      simp only [Set.mem_ofPred_eq, Pi.zero_apply] at hg ⊢
      intro hgi
      apply hg
      have hslice : (fun x => (x, g)) ⁻¹' C ⊆ (Submodule.span ℝ (Set.range g) : Set (Vec n)) := by
        intro a ha
        simp only [Set.mem_preimage, C, B, Set.mem_ofPred_eq] at ha
        have he : e.symm (a, g) = Fin.cons a g := by
          ext1 j
          refine Fin.cases ?_ ?_ j
          · simp [e]
          · intro j; simp [e]
        rw [he, linearIndependent_finCons] at ha
        by_contra hna
        exact ha ⟨hgi, hna⟩
      exact measure_mono_null hslice
        (A_gaussVec_submodule_eq_zero _ (A_span_ne_top_of_lt (by omega) g hgi))
    · exact (measurable_measure_prodMk_right hC).aemeasurable



/-! ### The random orthogonal law -/

/-- Gram–Schmidt matrix (columns = normalized Gram–Schmidt vectors). -/
noncomputable def A_Q (a : Fin n → Vec n) : Mat n :=
  fun i j => (InnerProductSpace.gramSchmidtNormed ℝ a j) i

lemma A_measurable_Q : Measurable (A_Q (n := n)) := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  have hc : Continuous (fun v : Vec n => v i) := by fun_prop
  exact hc.measurable.comp (A_gsN_measurable j)

/-- The right-invariant random orthogonal law. -/
noncomputable def A_roLaw (n : ℕ) : Measure (Mat n) :=
  (Measure.pi fun _ : Fin n => gaussVec n).map (fun a => (A_Q a).transpose)

instance A_roLaw_prob : IsProbabilityMeasure (A_roLaw n) := by
  unfold A_roLaw
  exact Measure.isProbabilityMeasure_map
    ((Continuous.matrix_transpose continuous_id).measurable.comp A_measurable_Q).aemeasurable

lemma A_Q_orth (a : Fin n → Vec n) (ha : LinearIndependent ℝ a) : IsOrth (A_Q a) := by
  have ho := InnerProductSpace.gramSchmidtNormed_orthonormal (𝕜 := ℝ) ha
  rw [orthonormal_iff_ite] at ho
  unfold IsOrth
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← ho i j, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [A_Q, mul_comm]

lemma A_roLaw_ae_orth : ∀ᵐ U ∂(A_roLaw n), IsOrth U := by
  unfold A_roLaw
  have hm : Measurable (fun a : Fin n → Vec n => (A_Q a).transpose) :=
    (Continuous.matrix_transpose continuous_id).measurable.comp A_measurable_Q
  rw [ae_map_iff hm.aemeasurable A_measurableSet_orth]
  filter_upwards [A_ae_linearIndependent (n := n) n le_rfl] with a ha
  exact (A_Q_orth a ha).transpose'

lemma A_Q_equiv (R : Mat n) (hR : IsOrth R) (a : Fin n → Vec n) :
    R * A_Q a = A_Q (fun j => mvec R (a j)) := by
  ext i j
  have := A_gsN_equiv (orthIso R hR) a j
  simp only [orthIso_apply] at this
  rw [A_Q, this, A_ofLp_mvec, Matrix.mul_apply]
  rfl

lemma A_pi_map (R : Mat n) (hR : IsOrth R) :
    (Measure.pi fun _ : Fin n => gaussVec n).map (fun a j => mvec R (a j)) =
      Measure.pi fun _ : Fin n => gaussVec n := by
  have := Measure.pi_map_pi (μ := fun _ : Fin n => gaussVec n) (f := fun _ => mvec R)
    (hμ := fun _ => by rw [gaussVec_map_mvec hR]; infer_instance)
    (fun _ => (A_continuous_mvec.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable)
  rw [this]; simp_rw [gaussVec_map_mvec hR]

lemma A_roLaw_right (R : Mat n) (hR : IsOrth R) :
    (A_roLaw n).map (fun U => U * R) = A_roLaw n := by
  unfold A_roLaw
  have hm : Measurable (fun a : Fin n → Vec n => (A_Q a).transpose) :=
    (Continuous.matrix_transpose continuous_id).measurable.comp A_measurable_Q
  have hmR : Measurable (fun U : Mat n => U * R) :=
    (Continuous.matrix_mul continuous_id continuous_const).measurable
  have hmv : Measurable (fun (a : Fin n → Vec n) (j : Fin n) => mvec R.transpose (a j)) := by
    refine measurable_pi_lambda _ fun j => ?_
    exact (A_continuous_mvec.comp (continuous_const.prodMk continuous_id)).measurable.comp
      (measurable_pi_apply j)
  rw [Measure.map_map hmR hm]
  conv_rhs => rw [← A_pi_map R.transpose hR.transpose']
  rw [Measure.map_map hm hmv]
  congr 1
  funext a
  simp only [Function.comp_apply]
  rw [← A_Q_equiv R.transpose hR.transpose', Matrix.transpose_mul, Matrix.transpose_transpose]

/-! ### Core lemma -/

theorem A_core_aux {T S : Type*} [MeasurableSpace T] [MeasurableSpace S]
    (act : Mat n → S → S) (hact : Measurable (fun p : Mat n × S => act p.1 p.2))
    (hmul : ∀ U R : Mat n, IsOrth U → IsOrth R → ∀ s, act (U * R) s = act U (act R s))
    (μ : Measure (T × S)) [IsProbabilityMeasure μ]
    (hinv : ∀ U : Mat n, IsOrth U → μ.map (fun p => (p.1, act U p.2)) = μ)
    (s0 : S) (horb : ∀ᵐ p ∂μ, ∃ R : Mat n, IsOrth R ∧ p.2 = act R s0) :
    μ = (μ.map Prod.fst).prod ((A_roLaw n).map (fun U => act U s0)) := by
  set κ := A_roLaw n with hκ
  have hact0 : Measurable (fun U : Mat n => act U s0) :=
    hact.comp (measurable_id.prodMk measurable_const)
  have hactU : ∀ U : Mat n, Measurable (fun s : S => act U s) := fun U =>
    hact.comp (measurable_const.prodMk measurable_id)
  ext B hB
  have hg : Measurable (fun q : Mat n × (T × S) => (q.2.1, act q.1 q.2.2)) :=
    (measurable_fst.comp measurable_snd).prodMk
      (hact.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  set C := (fun q : Mat n × (T × S) => (q.2.1, act q.1 q.2.2)) ⁻¹' B with hCdef
  have hC : MeasurableSet C := hg hB
  -- step 1
  have h1 : μ B = ∫⁻ U, μ (Prod.mk U ⁻¹' C) ∂κ := by
    have hae : ∀ᵐ U ∂κ, μ (Prod.mk U ⁻¹' C) = μ B := by
      filter_upwards [A_roLaw_ae_orth] with U hU
      have hmU : Measurable (fun p : T × S => (p.1, act U p.2)) :=
        measurable_fst.prodMk ((hactU U).comp measurable_snd)
      have := congrArg (fun ν => ν B) (hinv U hU)
      rw [Measure.map_apply hmU hB] at this
      rw [← this]
      rfl
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  rw [h1, ← Measure.prod_apply hC, Measure.prod_apply_symm hC]
  -- step 4
  have h4 : ∀ᵐ p ∂μ, κ ((fun U => (U, p)) ⁻¹' C) = κ {U | (p.1, act U s0) ∈ B} := by
    filter_upwards [horb] with p hp
    obtain ⟨R, hR, hpR⟩ := hp
    have hmR : Measurable (fun U : Mat n => U * R) :=
      (Continuous.matrix_mul continuous_id continuous_const).measurable
    have hD : MeasurableSet {U : Mat n | (p.1, act U s0) ∈ B} :=
      (measurable_const.prodMk hact0) hB
    have hset : (fun U => (U, p)) ⁻¹' C =ᵐ[κ] (fun U => U * R) ⁻¹' {U | (p.1, act U s0) ∈ B} := by
      filter_upwards [A_roLaw_ae_orth] with U hU
      change ((p.1, act U p.2) ∈ B) = ((p.1, act (U * R) s0) ∈ B)
      rw [hpR, hmul U R hU hR]
    rw [measure_congr hset, ← Measure.map_apply hmR hD, A_roLaw_right R hR]
  rw [lintegral_congr_ae h4]
  -- step 5
  have hmeas : Measurable (fun r : T => ((κ.map (fun U => act U s0)) (Prod.mk r ⁻¹' B))) :=
    measurable_measure_prodMk_left hB
  rw [Measure.prod_apply hB, lintegral_map hmeas measurable_fst]
  refine lintegral_congr fun p => ?_
  rw [Measure.map_apply hact0 (measurable_prodMk_left hB)]
  rfl

theorem core_prod {T S : Type*} [MeasurableSpace T] [MeasurableSpace S]
    (act : Mat n → S → S) (hact : Measurable (fun p : Mat n × S => act p.1 p.2))
    (hmul : ∀ U R : Mat n, IsOrth U → IsOrth R → ∀ s, act (U * R) s = act U (act R s))
    (μ : Measure (T × S)) [IsProbabilityMeasure μ]
    (hinv : ∀ U : Mat n, IsOrth U → μ.map (fun p => (p.1, act U p.2)) = μ)
    (s0 : S) (horb : ∀ᵐ p ∂μ, ∃ R : Mat n, IsOrth R ∧ p.2 = act R s0) :
    μ = (μ.map Prod.fst).prod (μ.map Prod.snd) := by
  have h := A_core_aux act hact hmul μ hinv s0 horb
  have h2 : μ.map Prod.snd = (A_roLaw n).map (fun U => act U s0) := by
    have := Measure.isProbabilityMeasure_map (μ := μ) (measurable_fst (α := T) (β := S)).aemeasurable
    rw [h, Measure.map_snd_prod, measure_univ, one_smul]
  conv_lhs => rw [h]
  rw [h2]

theorem core_eq {S : Type*} [MeasurableSpace S]
    (act : Mat n → S → S) (hact : Measurable (fun p : Mat n × S => act p.1 p.2))
    (hmul : ∀ U R : Mat n, IsOrth U → IsOrth R → ∀ s, act (U * R) s = act U (act R s))
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ U : Mat n, IsOrth U → μ.map (act U) = μ)
    (hν : ∀ U : Mat n, IsOrth U → ν.map (act U) = ν) (s0 : S)
    (hμo : ∀ᵐ s ∂μ, ∃ R : Mat n, IsOrth R ∧ s = act R s0)
    (hνo : ∀ᵐ s ∂ν, ∃ R : Mat n, IsOrth R ∧ s = act R s0) : μ = ν := by
  have hactU : ∀ U : Mat n, Measurable (fun s : S => act U s) := fun U =>
    hact.comp (measurable_const.prodMk measurable_id)
  have key : ∀ (ρ : Measure S) [IsProbabilityMeasure ρ],
      (∀ U : Mat n, IsOrth U → ρ.map (act U) = ρ) →
      (∀ᵐ s ∂ρ, ∃ R : Mat n, IsOrth R ∧ s = act R s0) →
      ρ = (A_roLaw n).map (fun U => act U s0) := by
    intro ρ _ hρ hρo
    set e : S ≃ᵐ PUnit.{1} × S := (MeasurableEquiv.punitProd).symm with he
    have hef : ∀ s, e s = (PUnit.unit, s) := fun s => rfl
    set ρ' := ρ.map e with hρ'
    have : IsProbabilityMeasure ρ' :=
      Measure.isProbabilityMeasure_map e.measurable.aemeasurable
    have hinv : ∀ U : Mat n, IsOrth U → ρ'.map (fun p => (p.1, act U p.2)) = ρ' := by
      intro U hU
      have hmU : Measurable (fun p : PUnit.{1} × S => (p.1, act U p.2)) :=
        measurable_fst.prodMk ((hactU U).comp measurable_snd)
      rw [hρ', Measure.map_map hmU e.measurable]
      have : (fun p : PUnit.{1} × S => (p.1, act U p.2)) ∘ e = e ∘ (act U) := by
        funext s; rfl
      rw [this, ← Measure.map_map e.measurable (hactU U), hρ U hU]
    have horb : ∀ᵐ p ∂ρ', ∃ R : Mat n, IsOrth R ∧ p.2 = act R s0 := by
      rw [hρ', e.measurableEmbedding.ae_map_iff]
      exact hρo
    have h := A_core_aux act hact hmul ρ' hinv s0 horb
    have h2 : ρ'.map Prod.snd = (A_roLaw n).map (fun U => act U s0) := by
      have := Measure.isProbabilityMeasure_map (μ := ρ')
        (measurable_fst (α := PUnit.{1}) (β := S)).aemeasurable
      rw [h, Measure.map_snd_prod, measure_univ, one_smul]
    rw [← h2, hρ', Measure.map_map measurable_snd e.measurable]
    have : (Prod.snd ∘ e) = id := by funext s; rfl
    rw [this, Measure.map_id]
  rw [key μ hμ hμo, key ν hν hνo]

/-! ### Transitivity -/

/-- the matrix whose columns are an orthonormal basis -/
noncomputable def A_matOfONB (b : OrthonormalBasis (Fin n) ℝ (Vec n)) : Mat n := fun i j => b j i

lemma A_matOfONB_orth (b : OrthonormalBasis (Fin n) ℝ (Vec n)) : IsOrth (A_matOfONB b) := by
  have ho := b.orthonormal
  rw [orthonormal_iff_ite] at ho
  unfold IsOrth
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← ho i j, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [A_matOfONB, mul_comm]

lemma A_matOfONB_single (b : OrthonormalBasis (Fin n) ℝ (Vec n)) (j : Fin n) :
    mvec (A_matOfONB b) (EuclideanSpace.single j 1) = b j := by
  ext i
  rw [A_ofLp_mvec]
  simp [A_matOfONB, PiLp.single_apply]

lemma A_ee_eq (i : ℕ) (h : i < n) : ee n i = EuclideanSpace.single (⟨i, h⟩ : Fin n) (1 : ℝ) := by
  simp [ee, h]

lemma A_card : Module.finrank ℝ (Vec n) = Fintype.card (Fin n) := by
  simp

lemma exists_orth_vec (hn : 1 ≤ n) (x : Vec n) (hx : ‖x‖ = 1) :
    ∃ R : Mat n, IsOrth R ∧ x = mvec R (ee n 0) := by
  set i0 : Fin n := ⟨0, hn⟩
  have hv : Orthonormal ℝ (({i0} : Set (Fin n)).domRestrict (fun _ => x)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    change inner ℝ x x = _
    simp only [Set.mem_singleton_iff] at hi hj
    subst hi hj
    simp [hx]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq A_card hv
  refine ⟨A_matOfONB b, A_matOfONB_orth b, ?_⟩
  rw [A_ee_eq 0 hn, A_matOfONB_single, hb i0 rfl]

lemma exists_orth_frame (hn : 2 ≤ n) (x v : Vec n) (hx : ‖x‖ = 1) (hv : ‖v‖ = 1)
    (hxv : inner ℝ x v = 0) : ∃ R : Mat n, IsOrth R ∧ (x, v) = actFr R (ee n 0, ee n 1) := by
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set w : Fin n → Vec n := fun i => if i = i0 then x else v with hw
  have hw0 : w i0 = x := by simp [hw]
  have hw1 : w i1 = v := by simp [hw, h01.symm]
  have hvx : inner ℝ v x = 0 := by rw [real_inner_comm]; exact hxv
  have hon : Orthonormal ℝ (({i0, i1} : Set (Fin n)).domRestrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    change inner ℝ (w i) (w j) = _
    simp only [Subtype.mk.injEq]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp [hw0, hx]
    · simp [hw0, hw1, h01, hxv]
    · simp [hw0, hw1, h01.symm, hvx]
    · simp [hw1, hv]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq A_card hon
  refine ⟨A_matOfONB b, A_matOfONB_orth b, ?_⟩
  simp only [actFr]
  rw [A_ee_eq 0 (by omega), A_ee_eq 1 (by omega), A_matOfONB_single, A_matOfONB_single,
    hb i0 (by simp), hb i1 (by simp), hw0, hw1]

lemma exists_orth_sub (m : ℕ) (hm : m ≤ n) (H : Submodule ℝ (Vec n))
    (hH : Module.finrank ℝ H = m) : ∃ R : Mat n, IsOrth R ∧ H = actSub R (H0 n m) := by
  set bH : OrthonormalBasis (Fin m) ℝ H := (stdOrthonormalBasis ℝ H).reindex (finCongr hH)
  set w : Fin n → Vec n := fun i => if h : i.val < m then (bH ⟨i.val, h⟩ : Vec n) else 0 with hw
  have hwi : ∀ i : Fin n, ∀ h : i.val < m, w i = (bH ⟨i.val, h⟩ : Vec n) := by
    intro i h; simp [hw, h]
  have hon : Orthonormal ℝ ({i : Fin n | i.val < m}.restrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    change inner ℝ (w i) (w j) = _
    simp only [Subtype.mk.injEq]
    rw [hwi i hi, hwi j hj, ← Submodule.coe_inner]
    have := (orthonormal_iff_ite.mp bH.orthonormal) ⟨i.val, hi⟩ ⟨j.val, hj⟩
    rw [this]
    congr 1
    simp [Fin.ext_iff]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq A_card hon
  set R := A_matOfONB b
  refine ⟨R, A_matOfONB_orth b, ?_⟩
  rw [actSub_of_orth (A_matOfONB_orth b), H0, Submodule.map_span]
  have hset : (Matrix.toEuclideanLin R) '' (ee n '' Set.Iio m) =
      Subtype.val '' Set.range bH := by
    ext y
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      refine ⟨bH ⟨i, hi⟩, ⟨_, rfl⟩, ?_⟩
      have hin : i < n := lt_of_lt_of_le hi hm
      change (bH ⟨i, hi⟩ : Vec n) = mvec R (ee n i)
      rw [A_ee_eq i hin, A_matOfONB_single, hb ⟨i, hin⟩ (by simpa using hi), hwi ⟨i, hin⟩ hi]
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      have hin : j.val < n := lt_of_lt_of_le j.isLt hm
      refine ⟨ee n j.val, ⟨j.val, j.isLt, rfl⟩, ?_⟩
      change mvec R (ee n j.val) = _
      rw [A_ee_eq j.val hin, A_matOfONB_single, hb ⟨j.val, hin⟩ (by simp), hwi ⟨j.val, hin⟩ j.isLt]
  rw [hset, show (Subtype.val '' Set.range bH) = (H.subtype) '' Set.range bH from rfl,
    Submodule.span_image, ← bH.coe_toBasis, bH.toBasis.span_eq, Submodule.map_subtype_top]

end VSPSqrt.L35Aux

namespace VSPSqrt.L35Aux

open MeasureTheory ProbabilityTheory Matrix Filter Topology

section B1sec
variable {n : ℕ}

/-- spectral matrix `U diag(f(λ)) Uᵀ` -/
noncomputable def B1_spec {G : Mat n} (hG : G.IsHermitian) (f : ℝ → ℝ) : Mat n :=
  (hG.eigenvectorUnitary : Mat n) * diagonal (fun i => f (hG.eigenvalues i)) *
    star (hG.eigenvectorUnitary : Mat n)

lemma B1_spec_id {G : Mat n} (hG : G.IsHermitian) : B1_spec hG id = G := by
  conv_rhs => rw [hG.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  simp [B1_spec]

lemma B1_spec_congr {G : Mat n} (hG : G.IsHermitian) {f g : ℝ → ℝ}
    (h : ∀ i, f (hG.eigenvalues i) = g (hG.eigenvalues i)) : B1_spec hG f = B1_spec hG g := by
  unfold B1_spec; congr 3; funext i; exact h i

lemma B1_spec_mul {G : Mat n} (hG : G.IsHermitian) (f g : ℝ → ℝ) :
    B1_spec hG f * B1_spec hG g = B1_spec hG (fun x => f x * g x) := by
  unfold B1_spec
  have hU := Unitary.coe_star_mul_self hG.eigenvectorUnitary
  calc _ = (hG.eigenvectorUnitary : Mat n) * diagonal (fun i => f (hG.eigenvalues i)) *
        (star (hG.eigenvectorUnitary : Mat n) * (hG.eigenvectorUnitary : Mat n)) *
        diagonal (fun i => g (hG.eigenvalues i)) * star (hG.eigenvectorUnitary : Mat n) := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc _ (diagonal _) (diagonal _),
          diagonal_mul_diagonal]

lemma B1_spec_add {G : Mat n} (hG : G.IsHermitian) (f g : ℝ → ℝ) :
    B1_spec hG f + B1_spec hG g = B1_spec hG (fun x => f x + g x) := by
  unfold B1_spec
  rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]

lemma B1_spec_const {G : Mat n} (hG : G.IsHermitian) (c : ℝ) :
    B1_spec hG (fun _ => c) = c • (1 : Mat n) := by
  unfold B1_spec
  have hU : (hG.eigenvectorUnitary : Mat n) * star (hG.eigenvectorUnitary : Mat n) = 1 :=
    Unitary.mul_star_self_of_mem hG.eigenvectorUnitary.prop
  have : diagonal (fun _ : Fin n => c) = c • (1 : Mat n) := by
    ext i j; simp [diagonal, Matrix.one_apply]
  rw [this, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]

lemma B1_spec_sub {G : Mat n} (hG : G.IsHermitian) (f g : ℝ → ℝ) :
    B1_spec hG f - B1_spec hG g = B1_spec hG (fun x => f x - g x) := by
  unfold B1_spec
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]

lemma B1_spec_pow {G : Mat n} (hG : G.IsHermitian) (f : ℝ → ℝ) (k : ℕ) :
    B1_spec hG f ^ k = B1_spec hG (fun x => f x ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    rw [B1_spec_const]; simp
  | succ k ih =>
    rw [pow_succ, ih, B1_spec_mul]
    simp only [pow_succ]

lemma B1_spec_inv {G : Mat n} (hG : G.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ i, f (hG.eigenvalues i) ≠ 0) :
    (B1_spec hG f)⁻¹ = B1_spec hG (fun x => (f x)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [B1_spec_mul]
  rw [B1_spec_congr hG (g := fun _ => 1) (fun i => mul_inv_cancel₀ (hf i)), B1_spec_const, one_smul]

lemma B1_spec_apply {G : Mat n} (hG : G.IsHermitian) (f : ℝ → ℝ) (a b : Fin n) :
    B1_spec hG f a b = ∑ k, (hG.eigenvectorBasis k) a * f (hG.eigenvalues k) *
      (hG.eigenvectorBasis k) b := by
  unfold B1_spec
  simp only [Matrix.mul_apply, diagonal, Matrix.of_apply, star_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply, star_trivial]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma B1_spec_trace {G : Mat n} (hG : G.IsHermitian) (f : ℝ → ℝ) :
    trace (B1_spec hG f) = ∑ i, f (hG.eigenvalues i) := by
  unfold B1_spec
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul,
    trace_diagonal]

lemma B1_spec_tendsto {G : Mat n} (hG : G.IsHermitian) (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (h : ∀ i, Tendsto (fun N => F N (hG.eigenvalues i)) atTop (𝓝 (f (hG.eigenvalues i))))
    (a b : Fin n) :
    Tendsto (fun N => B1_spec hG (F N) a b) atTop (𝓝 (B1_spec hG f a b)) := by
  simp_rw [B1_spec_apply]
  refine tendsto_finsetSum _ fun k _ => ?_
  exact ((h k).const_mul _).mul_const _

end B1sec

end VSPSqrt.L35Aux

namespace VSPSqrt.L35Aux

open MeasureTheory ProbabilityTheory Matrix Filter Topology

section B1sec2
variable {n : ℕ}

instance B1_borelMat : BorelSpace (Mat n) := inferInstanceAs (BorelSpace (Fin n → Fin n → ℝ))

noncomputable def B1_rn (N : ℕ) (y : ℝ) : ℝ :=
  (1 + y) ^ (2 * N) / ((1 + y) ^ (2 * N) + (1 - y) ^ (2 * N))

noncomputable def B1_step (y : ℝ) : ℝ := if 0 < y then 1 else if y = 0 then 1 / 2 else 0

lemma B1_den_pos (N : ℕ) (y : ℝ) : 0 < (1 + y) ^ (2 * N) + (1 - y) ^ (2 * N) := by
  rw [pow_mul, pow_mul]
  rcases le_or_gt y 0 with h | h
  · have : 0 < (1 - y) ^ 2 := by nlinarith
    have h2 : 0 ≤ ((1 + y) ^ 2) ^ N := by positivity
    have h3 : 0 < ((1 - y) ^ 2) ^ N := pow_pos this N
    linarith
  · have : 0 < (1 + y) ^ 2 := by nlinarith
    have h2 : 0 ≤ ((1 - y) ^ 2) ^ N := by positivity
    have h3 : 0 < ((1 + y) ^ 2) ^ N := pow_pos this N
    linarith

lemma B1_rn_tendsto (y : ℝ) : Tendsto (fun N => B1_rn N y) atTop (𝓝 (B1_step y)) := by
  rcases lt_trichotomy y 0 with h | h | h
  · have hs : B1_step y = 0 := by simp [B1_step, h.not_gt, h.ne]
    rw [hs]
    set r := ((1 + y) / (1 - y)) ^ 2 with hr
    have h1 : 0 < 1 - y := by linarith
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by
      rw [hr, div_pow, div_lt_one (by positivity)]; nlinarith
    have heq : ∀ N, B1_rn N y = r ^ N / (r ^ N + 1) := by
      intro N
      unfold B1_rn
      have hrN : r ^ N = (1 + y) ^ (2 * N) / (1 - y) ^ (2 * N) := by rw [hr, ← pow_mul, div_pow]
      rw [hrN]
      have : (1 - y) ^ (2 * N) ≠ 0 := pow_ne_zero _ h1.ne'
      field_simp
    simp_rw [heq]
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    have := ht.div (ht.add_const 1) (by norm_num)
    rw [zero_div] at this
    exact this
  · subst h
    have hs : B1_step 0 = 1 / 2 := by simp [B1_step]
    rw [hs]
    have : ∀ N, B1_rn N 0 = 1 / 2 := by intro N; simp [B1_rn]; norm_num
    simp_rw [this]; exact tendsto_const_nhds
  · have hs : B1_step y = 1 := by simp [B1_step, h]
    rw [hs]
    set r := ((1 - y) / (1 + y)) ^ 2 with hr
    have h1 : 0 < 1 + y := by linarith
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by
      rw [hr, div_pow, div_lt_one (by positivity)]; nlinarith
    have heq : ∀ N, B1_rn N y = 1 / (1 + r ^ N) := by
      intro N
      unfold B1_rn
      have hrN : r ^ N = (1 - y) ^ (2 * N) / (1 + y) ^ (2 * N) := by rw [hr, ← pow_mul, div_pow]
      rw [hrN]
      have : (1 + y) ^ (2 * N) ≠ 0 := pow_ne_zero _ h1.ne'
      field_simp
    simp_rw [heq]
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    have := (ht.const_add 1).inv₀ (by norm_num)
    simpa using this

/-- the rational matrix function `r_N(G - q)` -/
noncomputable def B1_R (N : ℕ) (G : Mat n) (q : ℝ) : Mat n :=
  (1 + (G - q • 1)) ^ (2 * N) * ((1 + (G - q • 1)) ^ (2 * N) + (1 - (G - q • 1)) ^ (2 * N))⁻¹

lemma B1_R_spec {G : Mat n} (hG : G.IsHermitian) (N : ℕ) (q : ℝ) :
    B1_R N G q = B1_spec hG (fun x => B1_rn N (x - q)) := by
  have hX : G - q • (1 : Mat n) = B1_spec hG (fun x => x - q) := by
    rw [← B1_spec_sub, B1_spec_const]
    congr 1; exact (B1_spec_id hG).symm
  have h1 : (1 : Mat n) = B1_spec hG (fun _ => 1) := by rw [B1_spec_const, one_smul]
  unfold B1_R
  rw [hX, h1, B1_spec_add, B1_spec_sub, B1_spec_pow, B1_spec_pow, B1_spec_add,
    B1_spec_inv _ _ (fun i => (B1_den_pos N _).ne'), B1_spec_mul]
  rfl

lemma B1_meas_entry (i j : Fin n) : Measurable (fun G : Mat n => G i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

lemma B1_meas_of_entries {α : Type*} [MeasurableSpace α] {A : α → Mat n}
    (h : ∀ i j, Measurable (fun x => A x i j)) : Measurable A :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => h i j

lemma B1_meas_matmul {α : Type*} [MeasurableSpace α] {A B : α → Mat n}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun x => A x * B x) := by
  refine B1_meas_of_entries fun i j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ =>
    ((B1_meas_entry i k).comp hA).mul ((B1_meas_entry k j).comp hB)

lemma B1_meas_inv : Measurable (fun A : Mat n => A⁻¹) := by
  refine B1_meas_of_entries fun i j => ?_
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  have hd : Continuous (fun A : Mat n => A.det) := continuous_id.matrix_det
  have ha : Continuous (fun A : Mat n => A.adjugate i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_id.matrix_adjugate)
  exact hd.measurable.inv.mul ha.measurable

lemma B1_meas_R (N : ℕ) : Measurable (fun p : Mat n × ℝ => B1_R N p.1 p.2) := by
  unfold B1_R
  have hX : Continuous (fun p : Mat n × ℝ => p.1 - p.2 • (1 : Mat n)) :=
    continuous_fst.sub (continuous_snd.smul continuous_const)
  have h1 : Continuous (fun p : Mat n × ℝ => (1 + (p.1 - p.2 • (1 : Mat n))) ^ (2 * N)) :=
    (continuous_const.add hX).pow _
  have h2 : Continuous (fun p : Mat n × ℝ => (1 + (p.1 - p.2 • (1 : Mat n))) ^ (2 * N) +
      (1 - (p.1 - p.2 • (1 : Mat n))) ^ (2 * N)) :=
    h1.add ((continuous_const.sub hX).pow _)
  exact B1_meas_matmul h1.measurable (B1_meas_inv.comp h2.measurable)

lemma B1_meas_herm : MeasurableSet {G : Mat n | G.IsHermitian} := by
  have : {G : Mat n | G.IsHermitian} = {G | G.conjTranspose = G} := rfl
  rw [this]
  exact (isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id).measurableSet

end B1sec2

end VSPSqrt.L35Aux

namespace VSPSqrt.L35Aux

open MeasureTheory ProbabilityTheory Matrix Filter Topology

section B1sec3
variable {n : ℕ}

lemma B1_count (N k : ℕ) (h : k ≤ N) :
    ∑ j : Fin N, (if (j : ℕ) < k then (1 : ℝ) else 0) = k := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then (1 : ℝ) else 0) N]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have : (Finset.range N).filter (fun j => j < k) = Finset.range k := by
    ext j; simp; omega
  rw [this, Finset.card_range]

lemma B1_sum_eig {G : Mat n} (hG : G.IsHermitian) (f : ℝ → ℝ) :
    ∑ i, f (hG.eigenvalues i) = ∑ j, f (hG.eigenvalues₀ j) := by
  unfold Matrix.IsHermitian.eigenvalues
  exact Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    (fun j => f (hG.eigenvalues₀ j))

lemma B1_step_nonneg (y : ℝ) : 0 ≤ B1_step y := by
  unfold B1_step; split_ifs <;> norm_num

lemma B1_step_le_one (y : ℝ) : B1_step y ≤ 1 := by
  unfold B1_step; split_ifs <;> norm_num

lemma B1_cnt_ge (hm : 0 < n / 2) {G : Mat n} (hG : G.IsHermitian) (q : ℝ)
    (h : q < hG.eigenvalues₀ ⟨n / 2 - 1, by simp; omega⟩) :
    ((n / 2 : ℕ) : ℝ) ≤ ∑ i, B1_step (hG.eigenvalues i - q) := by
  rw [B1_sum_eig hG (fun x => B1_step (x - q))]
  have hN : n / 2 ≤ Fintype.card (Fin n) := by simp; omega
  rw [← B1_count _ _ hN]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with hj
  · have hle : j ≤ (⟨n / 2 - 1, by simp; omega⟩ : Fin (Fintype.card (Fin n))) := by
      rw [Fin.le_def]; simp; omega
    have := hG.eigenvalues₀_antitone hle
    have hpos : 0 < hG.eigenvalues₀ j - q := by linarith
    simp [B1_step, hpos]
  · exact B1_step_nonneg _

lemma B1_cnt_lt (hm : 0 < n / 2) {G : Mat n} (hG : G.IsHermitian) (q : ℝ)
    (h : hG.eigenvalues₀ ⟨n / 2 - 1, by simp; omega⟩ < q) :
    ∑ i, B1_step (hG.eigenvalues i - q) < ((n / 2 : ℕ) : ℝ) := by
  rw [B1_sum_eig hG (fun x => B1_step (x - q))]
  have hN : n / 2 - 1 ≤ Fintype.card (Fin n) := by simp; omega
  have h2 : ∑ j, B1_step (hG.eigenvalues₀ j - q) ≤ ((n / 2 - 1 : ℕ) : ℝ) := by
    rw [← B1_count _ _ hN]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · exact B1_step_le_one _
    · have hle : (⟨n / 2 - 1, by simp; omega⟩ : Fin (Fintype.card (Fin n))) ≤ j := by
        rw [Fin.le_def]; simp; omega
      have := hG.eigenvalues₀_antitone hle
      have hneg : hG.eigenvalues₀ j - q < 0 := by linarith
      simp [B1_step, hneg, not_lt.2 hneg.le, hneg.ne]
  have h3 : ((n / 2 - 1 : ℕ) : ℝ) < ((n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n / 2 - 1 < n / 2)
  linarith

/-- counting function -/
noncomputable def B1_cnt (q : ℝ) (G : Mat n) : ℝ := by
  classical exact if hG : G.IsHermitian then ∑ i, B1_step (hG.eigenvalues i - q) else 0

lemma B1_meas_trace {α : Type*} [MeasurableSpace α] {A : α → Mat n} (hA : Measurable A) :
    Measurable (fun x => trace (A x)) := by
  unfold Matrix.trace
  exact Finset.measurable_sum _ fun i _ => (B1_meas_entry i i).comp hA

attribute [irreducible] B1_R

lemma B1_meas_R' {α : Type*} [MeasurableSpace α] (N : ℕ) {f : α → Mat n} {g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => B1_R N (f x) (g x)) :=
  (B1_meas_R N).comp (hf.prodMk hg)

lemma B1_cnt_herm {G : Mat n} (hG : G.IsHermitian) (q : ℝ) :
    B1_cnt q G = ∑ i, B1_step (hG.eigenvalues i - q) := by
  unfold B1_cnt; rw [dif_pos hG]

lemma B1_cnt_not {G : Mat n} (hG : ¬ G.IsHermitian) (q : ℝ) : B1_cnt q G = 0 := by
  unfold B1_cnt; rw [dif_neg hG]

lemma B1_meas_cnt (q : ℝ) : Measurable (B1_cnt (n := n) q) := by
  classical
  refine measurable_of_tendsto_metrizable
    (f := fun N G => if G.IsHermitian then trace (B1_R N G q) else 0) (fun N => ?_) ?_
  · have hR : Measurable (fun G : Mat n => B1_R N G q) := B1_meas_R' N measurable_id measurable_const
    exact Measurable.ite B1_meas_herm (B1_meas_trace hR) measurable_const
  · rw [tendsto_pi_nhds]; intro G
    by_cases hG : G.IsHermitian
    · rw [B1_cnt_herm hG]
      have : (fun N => if G.IsHermitian then trace (B1_R N G q) else 0) =
          fun N => ∑ i, B1_rn N (hG.eigenvalues i - q) := by
        funext N; rw [if_pos hG, B1_R_spec hG, B1_spec_trace]
      rw [this]
      exact tendsto_finsetSum _ fun i _ => B1_rn_tendsto _
    · rw [B1_cnt_not hG]
      have : (fun N => if G.IsHermitian then trace (B1_R N G q) else 0) = fun _ => 0 := by
        funext N; rw [if_neg hG]
      rw [this]
      exact tendsto_const_nhds

/-- the threshold eigenvalue -/
noncomputable def B1_c (hm : 0 < n / 2) (G : Mat n) : ℝ := by
  classical exact
    if hG : G.IsHermitian then hG.eigenvalues₀ ⟨n / 2 - 1, by simp; omega⟩ else 0

lemma B1_meas_c (hm : 0 < n / 2) : Measurable (B1_c (n := n) hm) := by
  classical
  refine measurable_of_Ioi fun a => ?_
  have hset : B1_c hm ⁻¹' Set.Ioi a =
      ({G : Mat n | G.IsHermitian} ∩ ⋃ q : ℚ, ({_G : Mat n | a < (q : ℝ)} ∩
        {G | ((n / 2 : ℕ) : ℝ) ≤ B1_cnt (q : ℝ) G})) ∪
      ({G : Mat n | G.IsHermitian}ᶜ ∩ {_G | a < 0}) := by
    ext G
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_union, Set.mem_inter_iff,
      Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_compl_iff]
    by_cases hG : G.IsHermitian
    · simp only [B1_c, hG, dif_pos, true_and, not_true_eq_false, false_and, or_false, B1_cnt]
      constructor
      · intro h
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
        exact ⟨q, hq1, B1_cnt_ge hm hG q hq2⟩
      · rintro ⟨q, hq1, hq2⟩
        by_contra hc
        push Not at hc
        rcases lt_or_ge (hG.eigenvalues₀ ⟨n / 2 - 1, by simp; omega⟩) q with h3 | h3
        · exact absurd hq2 (not_le.2 (B1_cnt_lt hm hG q h3))
        · linarith
    · simp only [B1_c, hG, dif_neg, not_false_eq_true, false_and, false_or, true_and]
  rw [hset]
  refine (B1_meas_herm.inter (MeasurableSet.iUnion fun q => ?_)).union
    (B1_meas_herm.compl.inter (MeasurableSet.const _))
  exact (MeasurableSet.const _).inter (measurableSet_le measurable_const (B1_meas_cnt _))

noncomputable def B1_ind (c x : ℝ) : ℝ := if c ≤ x then 1 else 0

/-- approximating projections -/
noncomputable def B1_PM (hm : 0 < n / 2) (M : ℕ) (G : Mat n) : Mat n := by
  classical exact
    if hG : G.IsHermitian then
      B1_spec hG (fun x => B1_step (x - (hG.eigenvalues₀ ⟨n / 2 - 1, by simp; omega⟩ -
        1 / ((M : ℝ) + 1))))
    else 0

/-- the spectral projection -/
noncomputable def B1_P (hm : 0 < n / 2) (G : Mat n) : Mat n := by
  classical exact
    if hG : G.IsHermitian then
      B1_spec hG (B1_ind (hG.eigenvalues₀ ⟨n / 2 - 1, by simp; omega⟩))
    else 0

lemma B1_meas_PM (hm : 0 < n / 2) (M : ℕ) : Measurable (B1_PM (n := n) hm M) := by
  classical
  refine B1_meas_of_entries fun i j => ?_
  refine measurable_of_tendsto_metrizable
    (f := fun N G => if G.IsHermitian then
      B1_R N G (B1_c hm G - 1 / ((M : ℝ) + 1)) i j else 0) (fun N => ?_) ?_
  · have hR : Measurable (fun G : Mat n => B1_R N G (B1_c hm G - 1 / ((M : ℝ) + 1))) :=
      B1_meas_R' N measurable_id ((B1_meas_c hm).sub measurable_const)
    exact Measurable.ite B1_meas_herm ((B1_meas_entry i j).comp hR) measurable_const
  · rw [tendsto_pi_nhds]; intro G
    by_cases hG : G.IsHermitian
    · have hc : B1_c hm G = hG.eigenvalues₀ ⟨n / 2 - 1, by simp; omega⟩ := by
        unfold B1_c; rw [dif_pos hG]
      have hP : B1_PM hm M G = B1_spec hG (fun x => B1_step (x -
          (hG.eigenvalues₀ ⟨n / 2 - 1, by simp; omega⟩ - 1 / ((M : ℝ) + 1)))) := by
        unfold B1_PM; rw [dif_pos hG]
      have : (fun N => if G.IsHermitian then
          B1_R N G (B1_c hm G - 1 / ((M : ℝ) + 1)) i j else 0) =
          fun N => B1_spec hG (fun x => B1_rn N (x -
            (hG.eigenvalues₀ ⟨n / 2 - 1, by simp; omega⟩ - 1 / ((M : ℝ) + 1)))) i j := by
        funext N; rw [if_pos hG, hc, B1_R_spec hG]
      rw [this, hP]
      exact B1_spec_tendsto hG (fun N x => B1_rn N (x -
            (hG.eigenvalues₀ ⟨n / 2 - 1, by simp; omega⟩ - 1 / ((M : ℝ) + 1))))
        (fun x => B1_step (x -
            (hG.eigenvalues₀ ⟨n / 2 - 1, by simp; omega⟩ - 1 / ((M : ℝ) + 1))))
        (fun k => B1_rn_tendsto _) i j
    · have hP : B1_PM hm M G = 0 := by unfold B1_PM; rw [dif_neg hG]
      have : (fun N => if G.IsHermitian then
          B1_R N G (B1_c hm G - 1 / ((M : ℝ) + 1)) i j else 0) = fun _ => 0 := by
        funext N; rw [if_neg hG]
      rw [this, hP]
      exact tendsto_const_nhds

lemma B1_meas_P (hm : 0 < n / 2) : Measurable (B1_P (n := n) hm) := by
  classical
  refine B1_meas_of_entries fun i j => ?_
  refine measurable_of_tendsto_metrizable (f := fun M G => B1_PM hm M G i j)
    (fun M => (B1_meas_entry i j).comp (B1_meas_PM hm M)) ?_
  rw [tendsto_pi_nhds]; intro G
  by_cases hG : G.IsHermitian
  · have h1 : ∀ M, B1_PM hm M G = B1_spec hG (fun x => B1_step (x -
          (hG.eigenvalues₀ ⟨n / 2 - 1, by simp; omega⟩ - 1 / ((M : ℝ) + 1)))) := by
      intro M; unfold B1_PM; rw [dif_pos hG]
    have h2 : B1_P hm G = B1_spec hG (B1_ind (hG.eigenvalues₀ ⟨n / 2 - 1, by simp; omega⟩)) := by
      unfold B1_P; rw [dif_pos hG]
    simp_rw [h1, h2]
    refine B1_spec_tendsto hG _ _ (fun k => ?_) i j
    set c := hG.eigenvalues₀ ⟨n / 2 - 1, by simp; omega⟩
    set l := hG.eigenvalues k
    by_cases hcl : c ≤ l
    · have : ∀ M : ℕ, B1_step (l - (c - 1 / ((M : ℝ) + 1))) = B1_ind c l := by
        intro M
        have hp : 0 < l - (c - 1 / ((M : ℝ) + 1)) := by
          have : 0 < 1 / ((M : ℝ) + 1) := by positivity
          linarith
        rw [B1_step, if_pos hp, B1_ind, if_pos hcl]
      simp_rw [this]; exact tendsto_const_nhds
    · push Not at hcl
      obtain ⟨M0, hM0⟩ := exists_nat_one_div_lt (sub_pos.2 hcl)
      have hind : B1_ind c l = 0 := by simp [B1_ind, not_le.2 hcl]
      rw [hind]
      refine tendsto_const_nhds.congr' ?_
      rw [EventuallyEq, eventually_atTop]
      refine ⟨M0, fun M hM => ?_⟩
      have h1 : 1 / ((M : ℝ) + 1) ≤ 1 / ((M0 : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right hM 1
      have hneg : l - (c - 1 / ((M : ℝ) + 1)) < 0 := by linarith
      rw [B1_step, if_neg (not_lt.2 hneg.le), if_neg hneg.ne]
  · have h1 : ∀ M, B1_PM hm M G = 0 := by intro M; unfold B1_PM; rw [dif_neg hG]
    have h2 : B1_P hm G = 0 := by unfold B1_P; rw [dif_neg hG]
    simp_rw [h1, h2]
    exact tendsto_const_nhds

end B1sec3

end VSPSqrt.L35Aux

namespace VSPSqrt.L35Aux

open MeasureTheory ProbabilityTheory Matrix Filter Topology

section B1sec4
variable {n : ℕ}

lemma B1_toCLM_spec {G : Mat n} (hG : G.IsHermitian) (f : ℝ → ℝ) (v : Vec n) :
    toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (B1_spec hG f) v =
      ∑ k, (f (hG.eigenvalues k) * inner ℝ (hG.eigenvectorBasis k) v) • hG.eigenvectorBasis k := by
  ext a
  rw [ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec, dotProduct, B1_spec_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma B1_eig_mem {G : Mat n} (hG : G.IsHermitian) (k : Fin n) :
    hG.eigenvectorBasis k ∈
      Module.End.eigenspace (Matrix.toEuclideanLin G) (hG.eigenvalues k) := by
  rw [Module.End.mem_eigenspace_iff]
  ext a
  have := congrFun (hG.mulVec_eigenvectorBasis k) a
  simpa [Matrix.toEuclideanLin_apply] using this

lemma B1_proj_eq (hm : 0 < n / 2) {G : Mat n} (hG : G.IsHermitian) :
    (topHalf n G).starProjection = toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (B1_P hm G) := by
  set c := hG.eigenvalues₀ ⟨n / 2 - 1, by simp; omega⟩ with hc
  have hT : topHalf n G = ⨆ (μ : ℝ) (_ : c ≤ μ),
      Module.End.eigenspace (Matrix.toEuclideanLin G) μ := by
    unfold topHalf; rw [dif_pos ⟨hG, hm⟩]
  have hP : B1_P hm G = B1_spec hG (B1_ind c) := by unfold B1_P; rw [dif_pos hG]
  rw [hP, hT]
  set K := ⨆ (μ : ℝ) (_ : c ≤ μ), Module.End.eigenspace (Matrix.toEuclideanLin G) μ
  have hsym := (Matrix.isSymmetric_toEuclideanLin_iff (A := G)).mpr hG
  set u := hG.eigenvectorBasis
  set lam := hG.eigenvalues
  ext1 v
  rw [B1_toCLM_spec]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : c ≤ lam k
    · refine Submodule.smul_mem _ _ ?_
      exact Submodule.mem_iSup_of_mem (lam k) (Submodule.mem_iSup_of_mem hk (B1_eig_mem hG k))
    · rw [show B1_ind c (lam k) = 0 from if_neg hk, zero_mul, zero_smul]
      exact zero_mem _
  · have hdecomp : v - ∑ k, (B1_ind c (lam k) * inner ℝ (u k) v) • u k =
        ∑ k, ((1 - B1_ind c (lam k)) * inner ℝ (u k) v) • u k := by
      conv_lhs => arg 1; rw [← u.sum_repr' v]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← sub_smul]; congr 1; ring
    have hle : K ≤ (ℝ ∙ (v - ∑ k, (B1_ind c (lam k) * inner ℝ (u k) v) • u k))ᗮ := by
      refine iSup₂_le fun μ hμ => ?_
      intro x hx
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      rw [Module.End.mem_eigenspace_iff] at hx
      rw [hdecomp, sum_inner]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [inner_smul_left]
      by_cases hk : c ≤ lam k
      · rw [show B1_ind c (lam k) = 1 from if_pos hk]; simp
      · have hne : lam k ≠ μ := by
          push Not at hk; exact (lt_of_lt_of_le hk hμ).ne
        have h1 : inner ℝ (Matrix.toEuclideanLin G (u k)) x =
            inner ℝ (u k) (Matrix.toEuclideanLin G x) := hsym _ _
        have h2 : Matrix.toEuclideanLin G (u k) = lam k • u k := by
          have := B1_eig_mem hG k
          rw [Module.End.mem_eigenspace_iff] at this; exact this
        rw [h2, hx, inner_smul_left, inner_smul_right] at h1
        have h3 : inner ℝ (u k) x = 0 := by
          simp only [conj_trivial] at h1
          have : (lam k - μ) * inner ℝ (u k) x = 0 := by linarith
          rcases mul_eq_zero.1 this with h | h
          · exact absurd (sub_eq_zero.1 h) hne
          · exact h
        rw [h3, mul_zero]
    intro w hw
    have := hle hw
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    exact this

theorem measurable_topHalf (n : ℕ) : Measurable (topHalf n) := by
  classical
  by_cases hm : 0 < n / 2
  · have hsp : Measurable (fun G : Mat n => (topHalf n G).starProjection) := by
      have : (fun G : Mat n => (topHalf n G).starProjection) =
          fun G => toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (B1_P hm G) := by
        funext G
        by_cases hG : G.IsHermitian
        · exact B1_proj_eq hm hG
        · have h1 : topHalf n G = ⊥ := by unfold topHalf; rw [dif_neg (fun h => hG h.1)]
          have h2 : B1_P hm G = 0 := by unfold B1_P; rw [dif_neg hG]
          rw [h1, h2, Submodule.starProjection_bot, map_zero]
      rw [this]
      have hc : Continuous (fun A : Mat n => toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A) :=
        LinearMap.continuous_of_finiteDimensional
          (toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).toAlgEquiv.toLinearEquiv.toLinearMap
      exact hc.measurable.comp (B1_meas_P hm)
    rw [measurable_iff_comap_le]
    show MeasurableSpace.comap (topHalf n) (MeasurableSpace.comap (fun H : Submodule ℝ (Vec n) =>
      H.starProjection) (borel _)) ≤ _
    rw [MeasurableSpace.comap_comp]
    exact measurable_iff_comap_le.mp hsp
  · have : topHalf n = fun _ => ⊥ := by
      funext G; unfold topHalf; rw [dif_neg (fun h => hm h.2)]
    rw [this]; exact measurable_const

end B1sec4

end VSPSqrt.L35Aux

namespace VSPSqrt.L35Aux

variable {n : ℕ}

/-! ## Module B2 -/

/-! ### Null zero sets of nonzero polynomials -/

instance B2_noAtoms : NullSingletonClass (gaussianReal 0 1) :=
  nullSingletonClass_gaussianReal (by norm_num)

lemma B2_zero_set_null : ∀ (N : ℕ) (P : MvPolynomial (Fin N) ℝ), P ≠ 0 →
    (Measure.pi fun _ : Fin N => gaussianReal 0 1) {x | MvPolynomial.eval x P = 0} = 0 := by
  intro N
  induction N with
  | zero =>
    intro P hP
    have : ∀ x : Fin 0 → ℝ, MvPolynomial.eval x P ≠ 0 := by
      intro x hx
      apply hP
      have hc : P = MvPolynomial.C (MvPolynomial.coeff 0 P) := by
        exact MvPolynomial.eq_C_of_isEmpty P
      rw [hc] at hx ⊢
      simp only [MvPolynomial.eval_C] at hx
      rw [hx, map_zero]
    have : {x : Fin 0 → ℝ | MvPolynomial.eval x P = 0} = ∅ := by
      ext x; simp [this x]
    rw [this, measure_empty]
  | succ N ih =>
    intro P hP
    set Q := MvPolynomial.finSuccEquiv ℝ N P with hQ
    have hQ0 : Q ≠ 0 := by
      rw [hQ]; exact (MvPolynomial.finSuccEquiv ℝ N).injective.ne (by simpa using hP)
    set c := Q.leadingCoeff
    have hc0 : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
    have ihc := ih c hc0
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => gaussianReal 0 1) 0
    set B := {x : Fin (N + 1) → ℝ | MvPolynomial.eval x P = 0}
    set C := e.symm ⁻¹' B
    have hBm : MeasurableSet B :=
      (isClosed_eq (MvPolynomial.continuous_eval P) continuous_const).measurableSet
    have hC : MeasurableSet C := e.symm.measurable hBm
    have hB : B = e ⁻¹' C := by simp [C, Set.preimage_preimage]
    rw [hB, hmp.measure_preimage_equiv, Measure.prod_apply_symm hC]
    rw [lintegral_eq_zero_iff' ((measurable_measure_prodMk_right hC).aemeasurable)]
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null ?_ ihc
    intro s hs
    simp only [Set.mem_ofPred_eq, Pi.zero_apply] at hs ⊢
    by_contra hcs
    apply hs
    have hslice : (fun y => (y, s)) ⁻¹' C ⊆
        {y | Polynomial.eval y (Polynomial.map (MvPolynomial.eval s) Q) = 0} := by
      intro y hy
      simp only [Set.mem_preimage, C, B, Set.mem_ofPred_eq] at hy
      have he : e.symm (y, s) = Fin.cons y s := by
        ext1 j
        refine Fin.cases ?_ ?_ j
        · simp [e]
        · intro j; simp [e]
      rw [he, MvPolynomial.eval_eq_eval_mv_eval'] at hy
      exact hy
    have hne : Polynomial.map (MvPolynomial.eval s) Q ≠ 0 := by
      intro h0
      have := congrArg (fun p => Polynomial.coeff p Q.natDegree) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact hcs this
    have hfin : {y | Polynomial.eval y (Polynomial.map (MvPolynomial.eval s) Q) = 0}.Finite := by
      refine (Polynomial.finite_setOfPred_isRoot hne).subset ?_
      intro y hy; exact hy
    exact measure_mono_null hslice (hfin.measure_zero _)

lemma B2_zero_set_null_fintype {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ) (hP : P ≠ 0) :
    (Measure.pi fun _ : σ => gaussianReal 0 1) {x | MvPolynomial.eval x P = 0} = 0 := by
  set e := Fintype.equivFin σ
  set P' := MvPolynomial.rename e P
  have hP' : P' ≠ 0 := by
    intro h; apply hP
    exact MvPolynomial.rename_injective _ e.injective (by simpa [P'] using h)
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card σ) => gaussianReal 0 1) e
  have hBm : MeasurableSet {y : Fin (Fintype.card σ) → ℝ | MvPolynomial.eval y P' = 0} :=
    (isClosed_eq (MvPolynomial.continuous_eval P') continuous_const).measurableSet
  have hset : {x : σ → ℝ | MvPolynomial.eval x P = 0} =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card σ) => ℝ) e) ⁻¹'
        {y | MvPolynomial.eval y P' = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, P', MvPolynomial.eval_rename]
    have : (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card σ) => ℝ) e) x ∘ ⇑e = x := by
      funext i
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_apply]
    rw [this]
  rw [hset, hmp.measure_preimage hBm.nullMeasurableSet]
  exact B2_zero_set_null _ P' hP'

lemma B2_pi_eq_infinitePi {ι : Type*} [Fintype ι] {X : ι → Type*} {mX : ∀ i, MeasurableSpace (X i)}
    (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] :
    Measure.pi μ = Measure.infinitePi μ := by
  classical
  refine Measure.eq_infinitePi μ fun s t ht => ?_
  have : Set.pi (↑s) t = Set.univ.pi (fun i => if i ∈ s then t i else Set.univ) := by
    ext x; simp only [Set.mem_pi, Finset.mem_coe, Set.mem_univ, true_implies]
    constructor
    · intro h i; split_ifs with hi
      · exact h i hi
      · trivial
    · intro h i hi; simpa [hi] using h i
  rw [this, Measure.pi_pi]
  simp_rw [apply_ite (fun S => μ _ S), measure_univ]
  exact Fintype.prod_ite_mem s (fun i => μ i (t i))

lemma B2_pi_map_curry {ι κ : Type*} [Fintype ι] [Fintype κ] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : ι × κ => ν).map (MeasurableEquiv.curry ι κ ℝ) =
      Measure.pi fun _ : ι => Measure.pi fun _ : κ => ν := by
  rw [B2_pi_eq_infinitePi, B2_pi_eq_infinitePi, B2_pi_eq_infinitePi]
  exact Measure.infinitePi_map_curry (fun _ _ => ν)

lemma B2_nested_null (P : MvPolynomial (Fin n × Fin n) ℝ) (hP : P ≠ 0) :
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      {g | MvPolynomial.eval (fun ij => g ij.1 ij.2) P = 0} = 0 := by
  rw [← B2_pi_map_curry]
  have hBm : MeasurableSet {g : Fin n → Fin n → ℝ | MvPolynomial.eval (fun ij => g ij.1 ij.2) P = 0} := by
    refine measurableSet_eq_fun ?_ measurable_const
    exact (MvPolynomial.continuous_eval P).measurable.comp (by fun_prop)
  rw [Measure.map_apply (MeasurableEquiv.curry (Fin n) (Fin n) ℝ).measurable hBm]
  have : (MeasurableEquiv.curry (Fin n) (Fin n) ℝ) ⁻¹'
      {g | MvPolynomial.eval (fun ij => g ij.1 ij.2) P = 0} = {x | MvPolynomial.eval x P = 0} := by
    ext x; simp [MeasurableEquiv.curry]
  rw [this]
  exact B2_zero_set_null_fintype P hP

/-! ### Krylov determinant -/

/-- Krylov matrix of the all-ones vector. -/
def B2_kry {R : Type*} [CommRing R] (G : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  fun i k => Matrix.mulVec (G ^ (k : ℕ)) (fun _ => (1 : R)) i

/-- The generic GOE-shaped matrix. -/
noncomputable def B2_genSym (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ) :=
  fun i j => if i = j then MvPolynomial.C (Real.sqrt 2) * MvPolynomial.X (i, i)
    else if i < j then MvPolynomial.X (i, j) else MvPolynomial.X (j, i)

noncomputable def B2_D (n : ℕ) : MvPolynomial (Fin n × Fin n) ℝ := (B2_kry (B2_genSym n)).det

lemma B2_eval_D (g : Fin n → Fin n → ℝ) :
    MvPolynomial.eval (fun ij => g ij.1 ij.2) (B2_D n) = (B2_kry (symOfRaw n g)).det := by
  set f := MvPolynomial.eval (fun ij : Fin n × Fin n => g ij.1 ij.2)
  have hS : (B2_genSym n).map f = symOfRaw n g := by
    ext i j
    simp only [Matrix.map_apply, B2_genSym, symOfRaw, f]
    split_ifs <;> simp
  unfold B2_D
  rw [RingHom.map_det]
  congr 1
  ext i k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, B2_kry]
  rw [RingHom.map_mulVec, Matrix.map_pow, hS]
  congr 1
  funext j; simp

lemma B2_D_ne (n : ℕ) : B2_D n ≠ 0 := by
  intro h
  set g0 : Fin n → Fin n → ℝ := fun i j => if i = j then ((i : ℝ) + 1) / Real.sqrt 2 else 0
  have h1 := B2_eval_D g0
  rw [h, map_zero] at h1
  set d : Fin n → ℝ := fun i => (i : ℝ) + 1
  have hs : symOfRaw n g0 = Matrix.diagonal d := by
    ext i j
    simp only [symOfRaw, g0, Matrix.diagonal_apply, d]
    by_cases hij : i = j
    · subst hij; simp; field_simp
    · simp [hij, Ne.symm hij]
  have hk : B2_kry (Matrix.diagonal d) = Matrix.vandermonde d := by
    ext i k
    simp [B2_kry, Matrix.diagonal_pow, Matrix.mulVec_diagonal, Matrix.vandermonde_apply]
  rw [hs, hk] at h1
  have hinj : Function.Injective d := by
    intro a b hab
    simp only [d, add_left_inj, Nat.cast_inj] at hab
    exact Fin.ext hab
  exact (Matrix.det_vandermonde_ne_zero_iff.mpr hinj) h1.symm

/-! ### Spectral facts -/

lemma B2_eig0_eq (G : Mat n) (hA : G.IsHermitian) :
    hA.eigenvalues₀ = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
      finrank_euclideanSpace := rfl

lemma B2_apply_basis (G : Mat n) (hA : G.IsHermitian) (k : Fin (Fintype.card (Fin n))) :
    Matrix.toEuclideanLin G ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
      finrank_euclideanSpace k) = hA.eigenvalues₀ k •
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace k := by
  have := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis
    finrank_euclideanSpace k
  rw [B2_eig0_eq]
  simpa using this

open Matrix in
lemma B2_inner_eq_dot (v w : Vec n) : inner ℝ v w = (WithLp.ofLp v) ⬝ᵥ (WithLp.ofLp w) := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

open Matrix in
lemma B2_inj_of_D (G : Mat n) (hA : G.IsHermitian) (hD : (B2_kry G).det ≠ 0) :
    Function.Injective hA.eigenvalues₀ := by
  intro i j hij
  by_contra hne
  apply hD
  set hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have hev : ∀ k, Matrix.toEuclideanLin G (b k) = hA.eigenvalues₀ k • b k :=
    fun k => B2_apply_basis G hA k
  set w : Vec n := WithLp.toLp 2 (fun _ => (1 : ℝ))
  set μ := hA.eigenvalues₀ i
  have hbb : ∀ k l, inner ℝ (b k) (b l) = if k = l then (1 : ℝ) else 0 := by
    intro k l
    have := b.orthonormal
    rw [orthonormal_iff_ite] at this
    exact this k l
  classical
  set v : Vec n := if inner ℝ (b i) w = 0 then b i else
    inner ℝ (b j) w • b i - inner ℝ (b i) w • b j
  have hv0 : v ≠ 0 := by
    by_cases h0 : inner ℝ (b i) w = 0
    · simp only [v, if_pos h0]
      intro h; have := hbb i i; rw [h, inner_zero_left] at this; simp at this
    · simp only [v, if_neg h0]
      intro h
      have := congrArg (fun u => inner ℝ (b j) u) h
      simp [inner_sub_right, inner_smul_right, hbb, Ne.symm hne] at this
      exact h0 this
  have hvw : inner ℝ v w = 0 := by
    by_cases h0 : inner ℝ (b i) w = 0
    · simp only [v, if_pos h0]; exact h0
    · simp only [v, if_neg h0, inner_sub_left, inner_smul_left]
      simp; ring
  have hTv : Matrix.toEuclideanLin G v = μ • v := by
    by_cases h0 : inner ℝ (b i) w = 0
    · simp only [v, if_pos h0]; exact hev i
    · simp only [v, if_neg h0, map_sub, map_smul, hev, μ, ← hij]
      rw [smul_sub, smul_comm _ μ, smul_comm _ μ]
  have hGv : G *ᵥ (WithLp.ofLp v) = μ • WithLp.ofLp v := by
    have := congrArg WithLp.ofLp hTv
    simpa [Matrix.toEuclideanLin_apply] using this
  have hGT : G.transpose = G := by
    have := hA.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hkry : ∀ k : ℕ, WithLp.ofLp v ⬝ᵥ ((G ^ k) *ᵥ (fun _ => (1 : ℝ))) = 0 := by
    intro k
    induction k with
    | zero =>
      have := hvw
      rw [B2_inner_eq_dot] at this
      simpa [w] using this
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hGT, hGv, smul_dotProduct, ih, smul_zero]
  refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨WithLp.ofLp v, ?_, ?_⟩
  · intro h; apply hv0
    have : v = WithLp.toLp 2 (WithLp.ofLp v) := rfl
    rw [this, h]; rfl
  · funext k
    exact hkry k

lemma B2_iSup_eq_span (G : Mat n) (hA : G.IsHermitian) (c : ℝ) :
    (⨆ (μ : ℝ) (_ : c ≤ μ), Module.End.eigenspace (Matrix.toEuclideanLin G) μ) =
      Submodule.span ℝ (Set.range fun k : {k // c ≤ hA.eigenvalues₀ k} =>
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
          (k : Fin (Fintype.card (Fin n)))) := by
  set hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have hev : ∀ k, Matrix.toEuclideanLin G (b k) = hA.eigenvalues₀ k • b k :=
    fun k => B2_apply_basis G hA k
  apply le_antisymm
  · refine iSup₂_le fun μ hμ => ?_
    intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    rw [← b.sum_repr' v]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : c ≤ hA.eigenvalues₀ k
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
    · have h1 : inner ℝ (Matrix.toEuclideanLin G (b k)) v =
          inner ℝ (b k) (Matrix.toEuclideanLin G v) := hT (b k) v
      rw [hev, hv, inner_smul_left, inner_smul_right] at h1
      have h2 : inner ℝ (b k) v = 0 := by
        have hne : hA.eigenvalues₀ k ≠ μ := by intro h; apply hk; rw [h]; exact hμ
        have h1' : hA.eigenvalues₀ k * inner ℝ (b k) v = μ * inner ℝ (b k) v := by
          simpa using h1
        have : (hA.eigenvalues₀ k - μ) * inner ℝ (b k) v = 0 := by
          rw [sub_mul, h1', sub_self]
        rcases mul_eq_zero.mp this with h | h
        · exact absurd (sub_eq_zero.mp h) hne
        · exact h
      rw [h2, zero_smul]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hk : b k ∈ Module.End.eigenspace (Matrix.toEuclideanLin G) (hA.eigenvalues₀ k) :=
      Module.End.mem_eigenspace_iff.mpr (hev k)
    exact (le_iSup₂ (f := fun μ (_ : c ≤ μ) =>
      Module.End.eigenspace (Matrix.toEuclideanLin G) μ) (hA.eigenvalues₀ k) k.2) hk

lemma B2_finrank (G : Mat n) (hA : G.IsHermitian) (hm : 0 < n / 2)
    (hinj : Function.Injective hA.eigenvalues₀) :
    Module.finrank ℝ (topHalf n G) = n / 2 := by
  unfold topHalf
  rw [dif_pos ⟨hA, hm⟩, B2_iSup_eq_span G hA]
  set hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  set a : Fin (Fintype.card (Fin n)) := ⟨n / 2 - 1, by simp; omega⟩
  have hli : LinearIndependent ℝ (fun k : {k // hA.eigenvalues₀ a ≤ hA.eigenvalues₀ k} => b k) :=
    b.orthonormal.linearIndependent.comp _ Subtype.val_injective
  rw [finrank_span_eq_card hli]
  have hsa : StrictAnti hA.eigenvalues₀ := hA.eigenvalues₀_antitone.strictAnti_of_injective hinj
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun k => hsa.le_iff_ge (a := a) (b := k)))]
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter fun k : Fin (Fintype.card (Fin n)) => k ≤ a) = Finset.Iic a := by
    ext k; simp
  rw [this, Fin.card_Iic]
  simp [a]; omega

lemma B2_symOfRaw_herm (g : Fin n → Fin n → ℝ) : (symOfRaw n g).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, symOfRaw]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, h.ne', not_lt.2 h.le]
  · subst h; simp
  · simp [h, h.ne, h.ne', not_lt.2 h.le]

theorem ae_finrank_topHalf (hn : 2 ≤ n) :
    ∀ᵐ G ∂(goe n), Module.finrank ℝ (topHalf n G) = n / 2 := by
  haveI : OpensMeasurableSpace (Mat n) :=
    inferInstanceAs (OpensMeasurableSpace (Fin n → Fin n → ℝ))
  set Z : Set (Mat n) := {G | G.conjTranspose ≠ G} ∪ {G | (B2_kry G).det = 0}
  have hZm : MeasurableSet Z := by
    refine MeasurableSet.union ?_ ?_
    · exact (isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id).measurableSet.compl
    · refine (isClosed_eq ?_ continuous_const).measurableSet
      refine Continuous.matrix_det ?_
      unfold B2_kry
      refine continuous_pi fun i => continuous_pi fun k => ?_
      exact (continuous_apply i).comp ((continuous_pow (k : ℕ)).matrix_mulVec continuous_const)
  have hZ : goe n Z = 0 := by
    unfold goe
    rw [Measure.map_apply (measurable_symOfRaw' n) hZm]
    refine measure_mono_null ?_ (B2_nested_null (B2_D n) (B2_D_ne n))
    intro g hg
    simp only [Set.mem_preimage, Z, Set.mem_union, Set.mem_ofPred_eq] at hg
    simp only [Set.mem_ofPred_eq, B2_eval_D]
    rcases hg with h | h
    · exact absurd (B2_symOfRaw_herm g) h
    · exact h
  rw [ae_iff]
  refine measure_mono_null ?_ hZ
  intro G hG
  simp only [Set.mem_ofPred_eq] at hG
  by_contra hGZ
  simp only [Z, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hGZ
  exact hG (B2_finrank G hGZ.1 (by omega) (B2_inj_of_D G hGZ.1 hGZ.2))

/-! ### Equivariance -/

lemma B2_UUt {U : Mat n} (hU : IsOrth U) : U * U.transpose = 1 :=
  mul_eq_one_comm.mp hU

lemma B2_actSub {U : Mat n} (hU : IsOrth U) (H : Submodule ℝ (Vec n)) :
    actSub U H = H.map (Matrix.toEuclideanLin U) := by
  unfold actSub; simp [hU]

open Matrix in
lemma B2_tel_mul (A B : Mat n) (v : Vec n) :
    Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec]

lemma B2_tel_one (v : Vec n) : Matrix.toEuclideanLin (1 : Mat n) v = v := by
  simp [Matrix.toEuclideanLin_apply]

lemma B2_herm_conj {U : Mat n} (hU : IsOrth U) (G : Mat n) :
    (U * G * U.transpose).IsHermitian ↔ G.IsHermitian := by
  have hUt : U.transpose.conjTranspose = U := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  have hUc : U.conjTranspose = U.transpose := Matrix.conjTranspose_eq_transpose_of_trivial U
  constructor
  · intro h
    have h2 := Matrix.isHermitian_conjTranspose_mul_mul U h
    rw [hUc] at h2
    have : U.transpose * (U * G * U.transpose) * U = G := by
      have hU' : U.transpose * U = 1 := hU
      calc U.transpose * (U * G * U.transpose) * U
          = (U.transpose * U) * G * (U.transpose * U) := by simp only [Matrix.mul_assoc]
        _ = G := by rw [hU']; simp
    rwa [this] at h2
  · intro h
    have h2 := Matrix.isHermitian_conjTranspose_mul_mul U.transpose h
    rwa [hUt] at h2

lemma B2_eig_conj {U : Mat n} (hU : IsOrth U) (G : Mat n) (hA : G.IsHermitian)
    (hB : (U * G * U.transpose).IsHermitian) : hB.eigenvalues₀ = hA.eigenvalues₀ := by
  have hc : (U * G * U.transpose).charpoly = G.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    have hU' : U.transpose * U = 1 := hU
    rw [hU', Matrix.one_mul]
  rw [← List.ofFn_inj, ← hB.sort_roots_charpoly_eq_eigenvalues₀,
    ← hA.sort_roots_charpoly_eq_eigenvalues₀, hc]

lemma B2_eigenspace_conj {U : Mat n} (hU : IsOrth U) (G : Mat n) (μ : ℝ) :
    Module.End.eigenspace (Matrix.toEuclideanLin (U * G * U.transpose)) μ =
      (Module.End.eigenspace (Matrix.toEuclideanLin G) μ).map (Matrix.toEuclideanLin U) := by
  have hU' : U.transpose * U = 1 := hU
  have hU'' : U * U.transpose = 1 := B2_UUt hU
  ext v
  simp only [Submodule.mem_map, Module.End.mem_eigenspace_iff]
  constructor
  · intro hv
    refine ⟨Matrix.toEuclideanLin U.transpose v, ?_, ?_⟩
    · have := congrArg (Matrix.toEuclideanLin U.transpose) hv
      rw [map_smul, B2_tel_mul, B2_tel_mul, ← B2_tel_mul U.transpose U, hU', B2_tel_one] at this
      exact this
    · rw [← B2_tel_mul, hU'', B2_tel_one]
  · rintro ⟨w, hw, rfl⟩
    rw [B2_tel_mul, B2_tel_mul, ← B2_tel_mul U.transpose U, hU', B2_tel_one, hw, map_smul]

theorem topHalf_conj (U G : Mat n) (hU : IsOrth U) :
    topHalf n (U * G * U.transpose) = actSub U (topHalf n G) := by
  rw [B2_actSub hU]
  unfold topHalf
  by_cases h2 : G.IsHermitian ∧ 0 < n / 2
  · have h1 : (U * G * U.transpose).IsHermitian ∧ 0 < n / 2 :=
      ⟨(B2_herm_conj hU G).mpr h2.1, h2.2⟩
    rw [dif_pos h1, dif_pos h2, B2_eig_conj hU G h2.1 h1.1]
    simp_rw [B2_eigenspace_conj hU, Submodule.map_iSup]
  · have h1 : ¬ ((U * G * U.transpose).IsHermitian ∧ 0 < n / 2) := by
      rwa [B2_herm_conj hU G]
    rw [dif_neg h1, dif_neg h2, Submodule.map_bot]

end VSPSqrt.L35Aux

namespace VSPSqrt.L35Aux

variable {n : ℕ}

/-! ## Module C1: Gaussian calculus -/

open scoped NNReal

lemma C1_int_pow (k : ℕ) : Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) := by
  have h : MemLp id ((k : ℝ≥0) : ENNReal) (gaussianReal 0 1) := memLp_id_gaussianReal (k : ℝ≥0)
  have h' : MemLp id (k : ENNReal) (gaussianReal 0 1) := by simpa using h
  refine (h'.integrable_norm_pow').mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  simp [norm_pow]

lemma C1_pdf_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
  simp [gaussianPDFReal]

lemma C1_hasDerivAt_pdf (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-(x * gaussianPDFReal 0 1 x)) x := by
  have hfun : gaussianPDFReal 0 1 = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) :=
    funext C1_pdf_eq
  rw [hfun]
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-x) x := by
    have := ((hasDerivAt_pow 2 x).neg).div_const 2
    exact this.congr_deriv (by push_cast; ring)
  have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  exact h2.congr_deriv (by beta_reduce; ring)

lemma C1_int_pow_pdf (k : ℕ) : Integrable (fun x : ℝ => x ^ k * gaussianPDFReal 0 1 x) := by
  have h := C1_int_pow k
  rw [gaussianReal_of_var_ne_zero _ (one_ne_zero)] at h
  rw [integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
    (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)] at h
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [toReal_gaussianPDF, smul_eq_mul, mul_comm]

lemma C1_moment_eq (k : ℕ) :
    ∫ x, x ^ k ∂(gaussianReal 0 1) = ∫ x, x ^ k * gaussianPDFReal 0 1 x := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  congr 1; funext x; simp [smul_eq_mul, mul_comm]

lemma C1_rec (r : ℕ) :
    ∫ x, x ^ (r + 2) ∂(gaussianReal 0 1) = (r + 1) * ∫ x, x ^ r ∂(gaussianReal 0 1) := by
  rw [C1_moment_eq, C1_moment_eq]
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => x ^ (r + 1)) (u' := fun x => ((r + 1 : ℕ) : ℝ) * x ^ r)
    (v := gaussianPDFReal 0 1) (v' := fun x => -(x * gaussianPDFReal 0 1 x))
    (fun x _ => by simpa using hasDerivAt_pow (r + 1) x)
    (fun x _ => C1_hasDerivAt_pdf x) ?_ ?_ ?_
  · have e1 : ∀ x : ℝ, x ^ (r + 1) * -(x * gaussianPDFReal 0 1 x) =
        -(x ^ (r + 2) * gaussianPDFReal 0 1 x) := fun x => by ring
    have e2 : ∀ x : ℝ, ((r + 1 : ℕ) : ℝ) * x ^ r * gaussianPDFReal 0 1 x =
        ((r : ℝ) + 1) * (x ^ r * gaussianPDFReal 0 1 x) := fun x => by push_cast; ring
    simp_rw [e1, e2, integral_neg, integral_const_mul] at key
    linarith
  · have := (C1_int_pow_pdf (r + 2)).neg
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, Pi.neg_apply]; ring
  · have := (C1_int_pow_pdf r).const_mul ((r + 1 : ℕ) : ℝ)
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply]; ring
  · exact C1_int_pow_pdf (r + 1)

theorem gauss_moment (i : ℕ) :
    ∫ x, x ^ i ∂(gaussianReal 0 1) =
      if Even i then (i.factorial : ℝ) / (2 ^ (i / 2) * ((i / 2).factorial : ℝ)) else 0 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i with
    | 0 => simp
    | 1 => simp [integral_id_gaussianReal]
    | r + 2 =>
      rw [C1_rec, ih r (by omega)]
      rcases Nat.even_or_odd r with hr | hr
      · obtain ⟨q, rfl⟩ := hr
        have h1 : Even (q + q + 2) := ⟨q + 1, by ring⟩
        have h2 : (q + q) / 2 = q := by omega
        have h3 : (q + q + 2) / 2 = q + 1 := by omega
        rw [if_pos ⟨q, rfl⟩, if_pos h1, h2, h3]
        rw [show q + q + 2 = (q + q + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
          Nat.factorial_succ q]
        push_cast
        field_simp
        ring
      · have h1 : ¬ Even (r + 2) := by
          rw [Nat.not_even_iff_odd]; exact hr.add_even even_two
        rw [if_neg (Nat.not_even_iff_odd.mpr hr), if_neg h1, mul_zero]

section C1Multi
open MvPolynomial

/-- The product Gaussian on coordinates. -/
noncomputable abbrev C1_pi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => gaussianReal 0 1

/-- 1D moments. -/
noncomputable abbrev C1_M (r : ℕ) : ℝ := ∫ x, x ^ r ∂(gaussianReal 0 1)

lemma C1_M_succ (r : ℕ) : C1_M (r + 1) = r * C1_M (r - 1) := by
  rcases r with _ | r
  · simp [C1_M, integral_id_gaussianReal]
  · simp only [C1_M]; rw [C1_rec]; simp

lemma C1_eval_monomial (w : Fin n → ℝ) (α : Fin n →₀ ℕ) (c : ℝ) :
    eval w (monomial α c) = c * ∏ i, w i ^ α i := by
  rw [eval_monomial, Finsupp.prod_fintype]; intro i; simp

lemma C1_int_mono (α : Fin n →₀ ℕ) :
    Integrable (fun w : Fin n → ℝ => ∏ i, w i ^ α i) (C1_pi n) :=
  Integrable.fintype_prod (f := fun i (x : ℝ) => x ^ α i) (fun i => C1_int_pow (α i))

lemma C1_integral_mono (α : Fin n → ℕ) :
    ∫ w : Fin n → ℝ, ∏ i, w i ^ α i ∂(C1_pi n) = ∏ i, C1_M (α i) :=
  integral_fintype_prod_eq_prod (f := fun i (x : ℝ) => x ^ α i)

lemma C1_int_poly (q : MvPolynomial (Fin n) ℝ) :
    Integrable (fun w : Fin n → ℝ => eval w q) (C1_pi n) := by
  induction q using MvPolynomial.induction_on' with
  | monomial α c =>
    simp_rw [C1_eval_monomial]; exact (C1_int_mono α).const_mul c
  | add p q hp hq => simp_rw [map_add]; exact hp.add hq

lemma C1_int_X_mul (i : Fin n) (q : MvPolynomial (Fin n) ℝ) :
    Integrable (fun w : Fin n → ℝ => w i * eval w q) (C1_pi n) := by
  have := C1_int_poly (X i * q)
  simpa using this

lemma C1_stein (i : Fin n) (q : MvPolynomial (Fin n) ℝ) :
    ∫ w, w i * eval w q ∂(C1_pi n) = ∫ w, eval w (pderiv i q) ∂(C1_pi n) := by
  classical
  induction q using MvPolynomial.induction_on' with
  | monomial α c =>
    simp_rw [pderiv_monomial, C1_eval_monomial]
    have hL : ∀ w : Fin n → ℝ, w i * (c * ∏ j, w j ^ α j) =
        c * ∏ j, w j ^ (fun j => α j + if j = i then 1 else 0) j := by
      intro w
      simp_rw [pow_add, Finset.prod_mul_distrib]
      simp [Finset.prod_ite_eq']
      ring
    simp_rw [hL]
    rw [integral_const_mul, integral_const_mul, C1_integral_mono, C1_integral_mono]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => C1_M ((α - Finsupp.single i 1 : Fin n →₀ ℕ) j))
        (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i, C1_M (α j + if j = i then 1 else 0) =
        ∏ j ∈ Finset.univ.erase i, C1_M ((α - Finsupp.single i 1 : Fin n →₀ ℕ) j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [hji, Finsupp.single_apply, Ne.symm hji]
    rw [hrest]
    simp only [if_true, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
    rw [C1_M_succ]
    ring
  | add p q hp hq =>
    simp_rw [map_add, mul_add]
    rw [integral_add (C1_int_X_mul i p) (C1_int_X_mul i q),
      integral_add (C1_int_poly _) (C1_int_poly _), hp, hq]

/-- Gaussian expectation of a homogeneous harmonic polynomial of positive degree vanishes. -/
lemma C1_hom_harm (l : ℕ) (hl : 1 ≤ l) (r : MvPolynomial (Fin n) ℝ) (hr : r.IsHomogeneous l)
    (hΔ : laplacianPoly r = 0) : ∫ w, eval w r ∂(C1_pi n) = 0 := by
  have hE := hr.sum_X_mul_pderiv
  have h1 : (l : ℝ) * ∫ w, eval w r ∂(C1_pi n) = ∫ w, eval w (laplacianPoly r) ∂(C1_pi n) := by
    rw [← integral_const_mul]
    have : ∀ w : Fin n → ℝ, (l : ℝ) * eval w r = eval w (l • r) := by
      intro w; simp [nsmul_eq_mul]
    simp_rw [this, ← hE, laplacianPoly, map_sum]
    rw [integral_finsetSum _ (fun i _ => C1_int_poly _),
      integral_finsetSum _ (fun i _ => C1_int_poly _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [map_mul, eval_X]
    exact C1_stein i _
  rw [hΔ] at h1
  simp only [map_zero, integral_zero] at h1
  have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  exact (mul_eq_zero.mp h1).resolve_left hl0

lemma C1_pderiv_deg0 (φ : MvPolynomial (Fin n) ℝ) (h : φ.IsHomogeneous 0) (i : Fin n) :
    pderiv i φ = 0 := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
  rw [h, pderiv_C]

/-- Laplacian of a homogeneous polynomial of degree `l` is homogeneous of degree `l - 2`, and
vanishes if `l < 2`. -/
lemma C1_lap_hom (l : ℕ) (r : MvPolynomial (Fin n) ℝ) (hr : r.IsHomogeneous l) :
    (laplacianPoly r).IsHomogeneous (l - 2) ∧ (l < 2 → laplacianPoly r = 0) := by
  constructor
  · unfold laplacianPoly
    have : ∀ i, (pderiv i (pderiv i r)).IsHomogeneous (l - 2) := by
      intro i
      have := (hr.pderiv (i := i)).pderiv (i := i)
      simpa [Nat.sub_sub] using this
    exact IsHomogeneous.sum _ _ _ fun i _ => this i
  · intro hl
    unfold laplacianPoly
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
    · rw [C1_pderiv_deg0 r hr, map_zero]
    · exact C1_pderiv_deg0 _ (by simpa using hr.pderiv (i := i)) i

lemma C1_comp_harm (r : MvPolynomial (Fin n) ℝ) (hΔ : laplacianPoly r = 0) (l : ℕ) :
    laplacianPoly (homogeneousComponent l r) = 0 := by
  have hdec : laplacianPoly r = ∑ l' ∈ Finset.range (r.totalDegree + 1),
      laplacianPoly (homogeneousComponent l' r) := by
    conv_lhs => rw [← sum_homogeneousComponent r]
    unfold laplacianPoly; simp_rw [map_sum]; rw [Finset.sum_comm]
  obtain ⟨hh, hz⟩ := C1_lap_hom l _ (homogeneousComponent_isHomogeneous l r)
  by_cases hl : l < 2
  · exact hz hl
  have key := congrArg (homogeneousComponent (l - 2)) hdec
  rw [hΔ, map_zero, map_sum] at key
  by_cases hlt : l ≤ r.totalDegree
  · rw [Finset.sum_eq_single l] at key
    · rw [homogeneousComponent_of_mem hh, if_pos rfl] at key; exact key.symm
    · intro l' _ hne
      obtain ⟨hh', hz'⟩ := C1_lap_hom l' _ (homogeneousComponent_isHomogeneous l' r)
      by_cases hl' : l' < 2
      · rw [hz' hl', map_zero]
      · rw [homogeneousComponent_of_mem hh', if_neg (by omega)]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [homogeneousComponent_eq_zero l r (by omega)]
    unfold laplacianPoly; simp

lemma C1_mean_zero_harm (r : MvPolynomial (Fin n) ℝ) (hΔ : laplacianPoly r = 0) :
    ∫ w, eval w r ∂(C1_pi n) = coeff 0 r := by
  conv_lhs => rw [← sum_homogeneousComponent r]
  simp_rw [map_sum]
  rw [integral_finsetSum _ (fun i _ => C1_int_poly _), Finset.sum_eq_single 0]
  · rw [homogeneousComponent_zero]; simp
  · intro l _ hl
    exact C1_hom_harm l (by omega) _ (homogeneousComponent_isHomogeneous l r)
      (C1_comp_harm r hΔ l)
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- translation substitution -/
noncomputable def C1_tr (y : Fin n → ℝ) : Fin n → MvPolynomial (Fin n) ℝ :=
  fun j => C (y j) + X j

lemma C1_eval_tr (y w : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    eval w (aeval (C1_tr y) p) = eval (fun i => y i + w i) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, aeval_X, eval_X, C1_tr, map_add, eval_C]

lemma C1_pderiv_tr (y : Fin n → ℝ) (i : Fin n) (q : MvPolynomial (Fin n) ℝ) :
    pderiv i (aeval (C1_tr y) q) = aeval (C1_tr y) (pderiv i q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, C1_tr, map_add, pderiv_C,
      zero_add, pderiv_X]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Pi.single_apply, Ne.symm hij, hij]

lemma C1_lap_tr (y : Fin n → ℝ) (q : MvPolynomial (Fin n) ℝ) :
    laplacianPoly (aeval (C1_tr y) q) = aeval (C1_tr y) (laplacianPoly q) := by
  unfold laplacianPoly
  simp_rw [map_sum, C1_pderiv_tr]

end C1Multi

theorem gauss_mean_value (p : MvPolynomial (Fin n) ℝ) (hΔ : laplacianPoly p = 0) (y : Vec n) :
    ∫ z, MvPolynomial.eval (fun i => (y + z) i) p ∂(gaussVec n) =
      MvPolynomial.eval (fun i => y i) p := by
  have hg : gaussVec n = (C1_pi n).map (WithLp.toLp 2) := by
    unfold gaussVec; exact (map_pi_eq_stdGaussian).symm
  have hm : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → Vec n) :=
    (PiLp.continuous_toLp 2 _).measurable
  rw [hg, integral_map hm.aemeasurable (by
    have : Continuous (fun z : Vec n => MvPolynomial.eval (fun i => (y + z) i) p) := by
      have hc := MvPolynomial.continuous_eval p
      refine hc.comp ?_
      exact continuous_pi fun i => (continuous_const.add (PiLp.continuous_apply 2 _ i))
    exact this.aestronglyMeasurable)]
  have h1 : ∀ w : Fin n → ℝ, MvPolynomial.eval (fun i => (y + WithLp.toLp 2 w) i) p =
      MvPolynomial.eval w (MvPolynomial.aeval (C1_tr (fun i => y i)) p) := by
    intro w; rw [C1_eval_tr]; rfl
  simp_rw [h1]
  rw [C1_mean_zero_harm _ (by rw [C1_lap_tr, hΔ, map_zero])]
  have h0 : MvPolynomial.coeff 0 (MvPolynomial.aeval (C1_tr fun i => y i) p) =
      MvPolynomial.eval (fun _ => (0 : ℝ)) (MvPolynomial.aeval (C1_tr fun i => y i) p) := by
    rw [MvPolynomial.eval_zero']; rfl
  rw [h0, C1_eval_tr]
  simp

end VSPSqrt.L35Aux

namespace VSPSqrt.L35Aux

variable {n : ℕ}

open Polynomial in
/-- `k`-th forward difference of a polynomial of degree `≤ k`. -/
lemma E_fwd (k : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ k) :
    ∑ l ∈ Finset.range (k + 1), ((-1 : ℝ) ^ (k - l) * (k.choose l : ℝ)) * P.eval (l : ℝ) =
      P.coeff k * (k.factorial : ℝ) := by
  have h1 := fwdDiff_iter_eq_sum_shift (h := (1 : ℝ)) (fun x : ℝ => P.eval x) k 0
  have hev : (fun x : ℝ => P.eval x) =
      (fun r : ℝ => ∑ i ∈ Finset.range k, P.coeff i * r ^ i) + P.coeff k • (fun r : ℝ => r ^ k) := by
    funext x
    rw [eval_eq_sum_range' (n := k + 1) (by omega), Finset.sum_range_succ]
    simp
  conv_lhs at h1 => rw [hev, fwdDiff_iter_add, fwdDiff_iter_sum_mul_pow_eq_zero,
    fwdDiff_iter_const_smul, fwdDiff_iter_eq_factorial]
  simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, zero_add, smul_eq_mul,
    Pi.natCast_apply] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [zsmul_eq_mul]

open Polynomial in
lemma E_one_sub_X_pow (i : ℕ) :
    ((1 - X : ℝ[X]) ^ i).natDegree ≤ i ∧ ((1 - X : ℝ[X]) ^ i).coeff i = (-1) ^ i := by
  have he : (1 - X : ℝ[X]) ^ i = C ((-1) ^ i) * (X - C 1) ^ i := by
    rw [C_pow, ← mul_pow]; congr 1; simp
  have hm : ((X - C (1 : ℝ)) ^ i).Monic := (monic_X_sub_C 1).pow i
  have hd : ((X - C (1 : ℝ)) ^ i).natDegree = i := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  rw [he]
  refine ⟨(natDegree_C_mul_le _ _).trans hd.le, ?_⟩
  rw [coeff_C_mul]
  have hc := hm.coeff_natDegree
  rw [hd] at hc
  rw [hc, mul_one]

open Polynomial in
theorem extract (k : ℕ) (hk : 1 ≤ k) (a : ℕ → ℝ) (κ : ℕ → ℕ → ℝ) (B : ℝ)
    (hP : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |∑ j ∈ Finset.range (k + 1), a j *
      ∑ i ∈ Finset.range (j + 1), κ j i * (t ^ 2) ^ (j - i) * (1 - t ^ 2) ^ i| ≤ B) :
    |a k * ∑ i ∈ Finset.range (k + 1), κ k i * (-1) ^ i| * (k.factorial : ℝ) / (k : ℝ) ^ k ≤
      2 ^ k * B := by
  set S : ℕ → ℝ[X] := fun j => ∑ i ∈ Finset.range (j + 1), C (κ j i) * X ^ (j - i) * (1 - X) ^ i
  set Q : ℝ[X] := ∑ j ∈ Finset.range (k + 1), C (a j) * S j
  have hSdeg : ∀ j, (S j).natDegree ≤ j := by
    intro j
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine (natDegree_mul_le).trans ?_
    have h2 := (E_one_sub_X_pow i).1
    have h3 : (C (κ j i) * X ^ (j - i) : ℝ[X]).natDegree ≤ j - i :=
      (natDegree_C_mul_le _ _).trans (by simp)
    omega
  have hScoeff : (S k).coeff k = ∑ i ∈ Finset.range (k + 1), κ k i * (-1) ^ i := by
    simp only [S, finsetSum_coeff]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (Nat.sub_le _ _),
      show k - (k - i) = i by omega, (E_one_sub_X_pow i).2]
  have hQdeg : Q.natDegree ≤ k := by
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact (natDegree_C_mul_le _ _).trans ((hSdeg j).trans hj')
  have hQcoeff : Q.coeff k = a k * ∑ i ∈ Finset.range (k + 1), κ k i * (-1) ^ i := by
    simp only [Q, finsetSum_coeff, coeff_C_mul]
    rw [Finset.sum_range_succ, hScoeff, Finset.sum_eq_zero, zero_add]
    intro j hj
    have hj' : j < k := Finset.mem_range.mp hj
    rw [coeff_eq_zero_of_natDegree_lt ((hSdeg j).trans_lt hj'), mul_zero]
  have hQeval : ∀ z : ℝ, Q.eval z = ∑ j ∈ Finset.range (k + 1), a j *
      ∑ i ∈ Finset.range (j + 1), κ j i * z ^ (j - i) * (1 - z) ^ i := by
    intro z; simp [Q, S, eval_finsetSum]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set R : ℝ[X] := Q.comp (C (1 / (k : ℝ)) * X)
  have hRdeg : R.natDegree ≤ k := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
    simp only [R, comp_C_mul_X_coeff]
    rw [coeff_eq_zero_of_natDegree_lt (hQdeg.trans_lt (by exact_mod_cast hN)), zero_mul]
  have hRcoeff : R.coeff k = Q.coeff k * (1 / (k : ℝ)) ^ k := by simp [R]
  have hfwd := E_fwd k R hRdeg
  have hbound : ∀ l ∈ Finset.range (k + 1), |R.eval (l : ℝ)| ≤ B := by
    intro l hl
    have hl' : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hz0 : 0 ≤ (l : ℝ) / k := by positivity
    have hz1 : (l : ℝ) / k ≤ 1 := by
      rw [div_le_one hkpos]; exact_mod_cast hl'
    have hev : R.eval (l : ℝ) = Q.eval ((l : ℝ) / k) := by
      simp only [R, eval_comp, eval_mul, eval_C, eval_X]; ring_nf
    have := hP (Real.sqrt ((l : ℝ) / k)) (Real.sqrt_nonneg _)
      (Real.sqrt_le_one.mpr hz1)
    rw [Real.sq_sqrt hz0, ← hQeval] at this
    rwa [hev]
  have hsum : |R.coeff k * (k.factorial : ℝ)| ≤ 2 ^ k * B := by
    rw [← hfwd]
    calc |∑ l ∈ Finset.range (k + 1), ((-1 : ℝ) ^ (k - l) * (k.choose l : ℝ)) * R.eval (l : ℝ)|
        ≤ ∑ l ∈ Finset.range (k + 1),
            |((-1 : ℝ) ^ (k - l) * (k.choose l : ℝ)) * R.eval (l : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * B := by
          refine Finset.sum_le_sum fun l hl => ?_
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left (hbound l hl) (by positivity)
      _ = 2 ^ k * B := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast Nat.sum_range_choose k
  rw [hRcoeff, hQcoeff] at hsum
  have hkk : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have heq : a k * (∑ i ∈ Finset.range (k + 1), κ k i * (-1) ^ i) * (1 / (k : ℝ)) ^ k *
      (k.factorial : ℝ) = (a k * ∑ i ∈ Finset.range (k + 1), κ k i * (-1) ^ i) *
        (k.factorial : ℝ) / (k : ℝ) ^ k := by
    rw [one_div, inv_pow]; field_simp
  rw [heq, abs_div, abs_mul, abs_of_pos hfac, abs_of_pos hkk] at hsum
  exact hsum


/-! ### `tri_solve` -/

open Polynomial in
lemma E_coef (m : ℕ) (c : ℕ → ℕ → ℝ) (r : ℝ)
    (h : ∀ a : ℝ, ∑ l ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m - l + 1),
      c l i * a ^ (m - l - i) = a ^ m * r) :
    ∀ L ≤ m, ∑ l ∈ Finset.range (L + 1), c l (L - l) = if L = 0 then r else 0 := by
  intro L hL
  set P : ℝ[X] := ∑ l ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m - l + 1),
    C (c l i) * X ^ (m - l - i)
  have hP : P = C r * X ^ m := by
    apply Polynomial.funext; intro a
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    rw [h a]; ring
  have hc := congrArg (fun Q : ℝ[X] => Q.coeff (m - L)) hP
  simp only [P, finsetSum_coeff, coeff_C_mul_X_pow] at hc
  have hin : ∀ l ∈ Finset.range (m + 1), (∑ i ∈ Finset.range (m - l + 1),
      (if m - L = m - l - i then c l i else 0)) = if l ≤ L then c l (L - l) else 0 := by
    intro l hl
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    by_cases hlL : l ≤ L
    · rw [if_pos hlL]
      rw [Finset.sum_congr rfl (g := fun i => if L - l = i then c l i else 0)]
      · rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]
      · intro i hi
        have hi' : i ≤ m - l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        congr 1
        apply propext; omega
    · rw [if_neg hlL]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : i ≤ m - l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl hin, ← Finset.sum_filter] at hc
  have hf : (Finset.range (m + 1)).filter (fun l => l ≤ L) = Finset.range (L + 1) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hf] at hc
  rw [hc]
  by_cases h0 : L = 0
  · subst h0; simp
  · rw [if_neg h0, if_neg (by omega)]

/-- Splitting a sum over `range (2J+1)` into even and odd indices. -/
lemma E_split (f : ℕ → ℝ) : ∀ J : ℕ, ∑ l ∈ Finset.range (2 * J + 1), f l =
    ∑ j ∈ Finset.range (J + 1), f (2 * j) + ∑ j ∈ Finset.range J, f (2 * j + 1) := by
  intro J
  induction J with
  | zero => simp
  | succ J ih =>
    rw [show 2 * (J + 1) + 1 = 2 * J + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ (fun j => f (2 * j)) (J + 1),
      Finset.sum_range_succ (fun j => f (2 * j + 1)) J]
    have e1 : 2 * J + 1 + 1 = 2 * (J + 1) := by ring
    rw [e1]
    abel

noncomputable def E_M (i : ℕ) : ℝ :=
  if Even i then (i.factorial : ℝ) / (2 ^ (i / 2) * ((i / 2).factorial : ℝ)) else 0

noncomputable def E_y (m l : ℕ) : ℝ :=
  if Even l then (-1 : ℝ) ^ (l / 2) * (m.factorial : ℝ) /
    (((m - l).factorial : ℝ) * 2 ^ (l / 2) * ((l / 2).factorial : ℝ)) else 0

lemma E_term (m J j : ℕ) (hj : j ≤ J) (hJ : 2 * J ≤ m) :
    ((m - 2 * j).choose (2 * J - 2 * j) : ℝ) * E_M (2 * J - 2 * j) * E_y m (2 * j) =
      (-1 : ℝ) ^ j * ((m.factorial : ℝ) / (((m - 2 * J).factorial : ℝ) * 2 ^ J *
        (J.factorial : ℝ))) * (J.choose j : ℝ) := by
  have he1 : Even (2 * J - 2 * j) := ⟨J - j, by omega⟩
  have he2 : Even (2 * j) := ⟨j, by omega⟩
  have hd1 : (2 * J - 2 * j) / 2 = J - j := by omega
  have hd2 : 2 * j / 2 = j := by omega
  simp only [E_M, E_y, if_pos he1, if_pos he2, hd1, hd2]
  have h1 : ((m - 2 * j).choose (2 * J - 2 * j) : ℝ) * ((2 * J - 2 * j).factorial : ℝ) *
      ((m - 2 * J).factorial : ℝ) = ((m - 2 * j).factorial : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (n := m - 2 * j) (k := 2 * J - 2 * j)
      (by omega)
    rw [show m - 2 * j - (2 * J - 2 * j) = m - 2 * J by omega] at this
    exact_mod_cast this
  have h2 : (J.choose j : ℝ) * (j.factorial : ℝ) * ((J - j).factorial : ℝ) =
      (J.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have h3 : (2 : ℝ) ^ J = 2 ^ (J - j) * 2 ^ j := by
    rw [← pow_add]; congr 1; omega
  rw [← h1, ← h2, h3]
  have : (0 : ℝ) < ((m - 2 * J).factorial : ℝ) := by positivity
  have : (0 : ℝ) < ((2 * J - 2 * j).factorial : ℝ) := by positivity
  have : (0 : ℝ) < ((J - j).factorial : ℝ) := by positivity
  have : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  have hc : (0 : ℝ) < ((m - 2 * j).choose (2 * J - 2 * j) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hc2 : (0 : ℝ) < (J.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  field_simp

lemma E_key (m L : ℕ) (hL1 : 1 ≤ L) (hLm : L ≤ m) :
    ∑ l ∈ Finset.range (L + 1), ((m - l).choose (L - l) : ℝ) * E_M (L - l) * E_y m l = 0 := by
  rcases Nat.even_or_odd L with ⟨J, hJ⟩ | hodd
  · have hJ' : L = 2 * J := by omega
    subst hJ'
    rw [E_split (fun l => ((m - l).choose (2 * J - l) : ℝ) * E_M (2 * J - l) * E_y m l) J]
    have hodd0 : ∑ j ∈ Finset.range J, ((m - (2 * j + 1)).choose (2 * J - (2 * j + 1)) : ℝ) *
        E_M (2 * J - (2 * j + 1)) * E_y m (2 * j + 1) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have : ¬ Even (2 * j + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨j, rfl⟩
      simp [E_y, this]
    rw [hodd0, add_zero]
    rw [Finset.sum_congr rfl (fun j hj => E_term m J j (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hj)) hLm)]
    have hJ0 : J ≠ 0 := by omega
    have halt : ∑ j ∈ Finset.range (J + 1), (-1 : ℝ) ^ j * (J.choose j : ℝ) = 0 := by
      have := Int.alternating_sum_range_choose_of_ne hJ0
      exact_mod_cast this
    have hfac : ∑ j ∈ Finset.range (J + 1), (-1 : ℝ) ^ j *
        ((m.factorial : ℝ) / (((m - 2 * J).factorial : ℝ) * 2 ^ J * (J.factorial : ℝ))) *
        (J.choose j : ℝ) = ((m.factorial : ℝ) / (((m - 2 * J).factorial : ℝ) * 2 ^ J *
        (J.factorial : ℝ))) * ∑ j ∈ Finset.range (J + 1), (-1 : ℝ) ^ j * (J.choose j : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hfac, halt, mul_zero]
  · refine Finset.sum_eq_zero fun l hl => ?_
    have hl' : l ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    by_cases hle : Even l
    · have : ¬ Even (L - l) := by
        rw [Nat.even_sub hl']; intro h
        exact (Nat.not_even_iff_odd.mpr hodd) (h.mpr hle)
      simp [E_M, this]
    · simp [E_y, hle]

theorem tri_solve (m : ℕ) (M μ e : ℕ → ℝ)
    (hM : ∀ i, M i = if Even i then (i.factorial : ℝ) / (2 ^ (i / 2) * ((i / 2).factorial : ℝ))
      else 0)
    (hμ0 : μ 0 = 1) (hμ : ∀ l, 0 < μ l)
    (h : ∀ a : ℝ, ∑ l ∈ Finset.range (m + 1),
      (∑ i ∈ Finset.range (m - l + 1), ((m - l).choose i : ℝ) * a ^ (m - l - i) * M i) *
        μ l * e l = a ^ m * e 0) :
    ∀ l ≤ m, e l = (if Even l then (-1 : ℝ) ^ (l / 2) * (m.factorial : ℝ) /
      (((m - l).factorial : ℝ) * 2 ^ (l / 2) * ((l / 2).factorial : ℝ) * μ l) else 0) * e 0 := by
  have hMM : M = E_M := funext fun i => by rw [hM i, E_M]
  subst hMM
  set T : ℕ → ℝ := fun l => if Even l then (-1 : ℝ) ^ (l / 2) * (m.factorial : ℝ) /
      (((m - l).factorial : ℝ) * 2 ^ (l / 2) * ((l / 2).factorial : ℝ) * μ l) else 0 with hT
  have hTy : ∀ l, T l * μ l = E_y m l := by
    intro l
    have := hμ l
    simp only [hT, E_y]
    split_ifs
    · field_simp
    · simp
  have hcoef := E_coef m (fun l i => ((m - l).choose i : ℝ) * E_M i * μ l * e l) (e 0)
    (fun a => by
      rw [← h a]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring)
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro hLm
    show e L = T L * e 0
    by_cases hL0 : L = 0
    · subst hL0
      have he0 : Even 0 := ⟨0, rfl⟩
      have : T 0 = 1 := by
        simp only [hT, if_pos he0, Nat.zero_div, pow_zero, Nat.sub_zero,
          Nat.factorial_zero, Nat.cast_one, mul_one, hμ0]
        have : (0 : ℝ) < (m.factorial : ℝ) := by positivity
        field_simp
      rw [this, one_mul]
    · have hc := hcoef L hLm
      rw [if_neg hL0, Finset.sum_range_succ] at hc
      have hrest : ∑ l ∈ Finset.range L, ((m - l).choose (L - l) : ℝ) * E_M (L - l) * μ l * e l =
          (∑ l ∈ Finset.range L, ((m - l).choose (L - l) : ℝ) * E_M (L - l) * E_y m l) * e 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlL := Finset.mem_range.mp hl
        rw [ih l hlL (by omega), ← hTy l]; ring
      have hk := E_key m L (by omega) hLm
      rw [Finset.sum_range_succ] at hk
      rw [hrest] at hc
      simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul] at hc hk
      have hM0 : E_M 0 = 1 := by simp [E_M]
      rw [hM0] at hc hk
      have hμL := hμ L
      have : μ L * e L = μ L * (T L * e 0) := by
        rw [← mul_assoc, mul_comm (μ L) (T L), hTy L]
        have hS : (∑ x ∈ Finset.range L, ((m - x).choose (L - x) : ℝ) * E_M (L - x) * E_y m x)
            = -E_y m L := by linarith
        rw [hS] at hc
        linarith
      exact mul_left_cancel₀ hμL.ne' this

end VSPSqrt.L35Aux

namespace VSPSqrt.L35Aux

variable {n : ℕ}
/-! ## Module C2 -/

section C2Expand
open MvPolynomial

/-- exponent `(m-l, l)` in two variables -/
noncomputable def C2_dd (m l : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (m - l) + Finsupp.single 1 l

/-- generic two-variable expansion of `p(α x + β v)` -/
noncomputable def C2_Rgen (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin 2) (MvPolynomial (Fin n ⊕ Fin n) ℝ) :=
  aeval (fun i : Fin n => C (X (Sum.inl i)) * X 0 + C (X (Sum.inr i)) * X 1) p

/-- `Q_l(x,v)`: coefficient of `α^{m-l} β^l` in `p(αx+βv)`. -/
noncomputable def C2_Q (p : MvPolynomial (Fin n) ℝ) (m l : ℕ) (x v : Vec n) : ℝ :=
  eval (Sum.elim (fun i => x i) (fun i => v i)) (coeff (C2_dd m l) (C2_Rgen p))

lemma C2_Rgen_hom (p : MvPolynomial (Fin n) ℝ) (m : ℕ) (hp : p.IsHomogeneous m) :
    (C2_Rgen p).IsHomogeneous m := by
  have := hp.aeval (fun i : Fin n => C (X (Sum.inl i)) * X 0 + C (X (Sum.inr i)) * X 1
    : Fin n → MvPolynomial (Fin 2) (MvPolynomial (Fin n ⊕ Fin n) ℝ)) (n := 1)
    (fun i => (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _))
  simpa [C2_Rgen] using this

lemma C2_eval_map_Rgen (p : MvPolynomial (Fin n) ℝ) (x v : Vec n) (α β : ℝ) :
    eval ![α, β] (map (eval (Sum.elim (fun i => x i) (fun i => v i))) (C2_Rgen p)) =
      eval (fun i => α * x i + β * v i) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [C2_Rgen]
  | add p q hp hq => simp only [C2_Rgen, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [C2_Rgen, map_mul] at *
    rw [hp]; simp; left; ring

lemma C2_expand_hom (R : MvPolynomial (Fin 2) ℝ) (m : ℕ) (hR : R.IsHomogeneous m) (α β : ℝ) :
    eval ![α, β] R = ∑ l ∈ Finset.range (m + 1), coeff (C2_dd m l) R * (α ^ (m - l) * β ^ l) := by
  classical
  rw [eval_eq']
  have hsub : R.support ⊆ (Finset.range (m + 1)).image (C2_dd m) := by
    intro d hd
    have h := hR (mem_support_iff.mp hd)
    simp only [Finsupp.weight_apply, Finsupp.sum_fintype, Pi.one_apply, smul_eq_mul, mul_one,
      Fin.sum_univ_two, implies_true] at h
    rw [Finset.mem_image]
    refine ⟨d 1, Finset.mem_range.mpr (by omega), ?_⟩
    ext i; fin_cases i <;> simp [C2_dd] <;> omega
  rw [Finset.sum_subset hsub (fun d _ hd => by
    rw [notMem_support_iff.mp hd, zero_mul])]
  rw [Finset.sum_image (fun a _ b _ h => by
    have := congrArg (fun d => d 1) h; simpa [C2_dd] using this)]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  simp [C2_dd, Fin.prod_univ_two]

/-- Expansion of `p(αx+βv)` in powers of `α, β`. -/
lemma C2_expand (p : MvPolynomial (Fin n) ℝ) (m : ℕ) (hp : p.IsHomogeneous m) (x v : Vec n)
    (α β : ℝ) :
    eval (fun i => (α • x + β • v) i) p =
      ∑ l ∈ Finset.range (m + 1), α ^ (m - l) * β ^ l * C2_Q p m l x v := by
  have h1 : (fun i => (α • x + β • v) i) = fun i => α * x i + β * v i := by
    funext i; simp
  rw [h1, ← C2_eval_map_Rgen,
    C2_expand_hom _ m ((C2_Rgen_hom p m hp).map _)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coeff_map, C2_Q]; ring

lemma C2_Q_zero (p : MvPolynomial (Fin n) ℝ) (m : ℕ) (hp : p.IsHomogeneous m) (x v : Vec n) :
    C2_Q p m 0 x v = eval (fun i => x i) p := by
  have h := C2_expand p m hp x v 1 0
  have h2 : (fun i => ((1 : ℝ) • x + (0 : ℝ) • v) i) = fun i => x i := by funext i; simp
  rw [h2] at h
  rw [h, Finset.sum_eq_single 0]
  · simp
  · intro l _ hl; simp [zero_pow hl]
  · simp

lemma C2_eval_smul (p : MvPolynomial (Fin n) ℝ) (m : ℕ) (hp : p.IsHomogeneous m) (x : Vec n)
    (α : ℝ) : eval (fun i => (α • x) i) p = α ^ m * eval (fun i => x i) p := by
  have h := C2_expand p m hp x 0 α 0
  have h2 : (fun i => (α • x + (0 : ℝ) • (0 : Vec n)) i) = fun i => (α • x) i := by
    funext i; simp
  rw [h2] at h
  rw [h, Finset.sum_eq_single 0, C2_Q_zero p m hp]
  · simp
  · intro l _ hl; simp [zero_pow hl]
  · simp

lemma C2_continuous_Q (p : MvPolynomial (Fin n) ℝ) (m l : ℕ) :
    Continuous (fun q : Vec n × Vec n => C2_Q p m l q.1 q.2) := by
  unfold C2_Q
  refine (MvPolynomial.continuous_eval _).comp ?_
  refine continuous_pi fun j => ?_
  cases j with
  | inl i => exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp continuous_fst
  | inr i => exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp continuous_snd

lemma C2_abs_coord_le (x : Vec n) (i : Fin n) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  simpa [Real.norm_eq_abs] using this

/-- polynomial evaluation is bounded on the unit cube -/
lemma C2_eval_le_of_coord {σ : Type*} [Fintype σ] (q : MvPolynomial σ ℝ) (w : σ → ℝ)
    (hw : ∀ i, |w i| ≤ 1) :
    |eval w q| ≤ ∑ d ∈ q.support, |coeff d q| := by
  rw [eval_eq']
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun i _ => abs_nonneg _) fun i _ => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hw i)

lemma C2_Q_bound (p : MvPolynomial (Fin n) ℝ) (m l : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x v : Vec n, ‖x‖ ≤ 1 → ‖v‖ ≤ 1 → |C2_Q p m l x v| ≤ c := by
  set q := coeff (C2_dd m l) (C2_Rgen p)
  refine ⟨∑ d ∈ q.support, |coeff d q|, Finset.sum_nonneg (fun d _ => abs_nonneg _),
    fun x v hx hv => ?_⟩
  unfold C2_Q
  refine C2_eval_le_of_coord _ _ fun j => ?_
  cases j with
  | inl i => exact (C2_abs_coord_le x i).trans hx
  | inr i => exact (C2_abs_coord_le v i).trans hv

/-- polynomial growth bound -/
lemma C2_eval_growth (p : MvPolynomial (Fin n) ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ w : Vec n, |eval (fun i => w i) p| ≤ c * (1 + ‖w‖) ^ p.totalDegree := by
  refine ⟨∑ d ∈ p.support, |coeff d p|, Finset.sum_nonneg (fun d _ => abs_nonneg _),
    fun w => ?_⟩
  rw [eval_eq', Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Finset.abs_prod]
  have h1 : 1 ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
  calc ∏ i, |w i ^ d i| ≤ ∏ i, (1 + ‖w‖) ^ d i :=
        Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) ((C2_abs_coord_le w i).trans (by linarith)) _
    _ = (1 + ‖w‖) ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + ‖w‖) ^ p.totalDegree := by
        refine pow_le_pow_right₀ h1 ?_
        have := le_totalDegree hd
        simpa [Finsupp.sum_fintype] using this

end C2Expand

section C2Setup

/-- the product Gaussian law of `(Z₁, Z₂)` -/
noncomputable def C2_μ2 (n : ℕ) : Measure (Vec n × Vec n) := (gaussVec n).prod (gaussVec n)

instance C2_μ2_prob : IsProbabilityMeasure (C2_μ2 n) := by
  unfold C2_μ2; infer_instance

/-- `ξ = ⟨X, Z₂⟩` -/
noncomputable def C2_ξ (q : Vec n × Vec n) : ℝ := inner ℝ (direction q.1) q.2
/-- `W = Z₂ - ξ X` -/
noncomputable def C2_W (q : Vec n × Vec n) : Vec n := q.2 - C2_ξ q • direction q.1
/-- `ρ = |W|` -/
noncomputable def C2_ρ (q : Vec n × Vec n) : ℝ := ‖C2_W q‖

lemma C2_Vdir_eq (q : Vec n × Vec n) : Vdir (direction q.1) q.2 = direction (C2_W q) := rfl

lemma C2_measurable_ξ : Measurable (C2_ξ : Vec n × Vec n → ℝ) := by
  unfold C2_ξ
  exact (measurable_direction.comp measurable_fst).inner measurable_snd

lemma C2_measurable_W : Measurable (C2_W : Vec n × Vec n → Vec n) := by
  unfold C2_W
  exact measurable_snd.sub (C2_measurable_ξ.smul (measurable_direction.comp measurable_fst))

lemma C2_measurable_ρ : Measurable (C2_ρ : Vec n × Vec n → ℝ) :=
  C2_measurable_W.norm

lemma C2_measurable_X : Measurable (fun q : Vec n × Vec n => direction q.1) :=
  measurable_direction.comp measurable_fst

lemma C2_measurable_V : Measurable (fun q : Vec n × Vec n => Vdir (direction q.1) q.2) := by
  change Measurable (fun q : Vec n × Vec n => direction (C2_W q))
  exact measurable_direction.comp C2_measurable_W

lemma C2_norm_direction_le (y : Vec n) : ‖direction y‖ ≤ 1 := by
  unfold direction
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

lemma C2_norm_direction (y : Vec n) (hy : y ≠ 0) : ‖direction y‖ = 1 := by
  unfold direction
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

lemma C2_abs_ξ_le (q : Vec n × Vec n) : |C2_ξ q| ≤ ‖q.2‖ := by
  unfold C2_ξ
  calc |inner ℝ (direction q.1) q.2| ≤ ‖direction q.1‖ * ‖q.2‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * ‖q.2‖ := mul_le_mul_of_nonneg_right (C2_norm_direction_le _) (norm_nonneg _)
    _ = ‖q.2‖ := one_mul _

lemma C2_ρ_le (q : Vec n × Vec n) : C2_ρ q ≤ 2 * ‖q.2‖ := by
  unfold C2_ρ C2_W
  calc ‖q.2 - C2_ξ q • direction q.1‖ ≤ ‖q.2‖ + ‖C2_ξ q • direction q.1‖ := norm_sub_le _ _
    _ ≤ ‖q.2‖ + ‖q.2‖ := by
        gcongr
        rw [norm_smul, Real.norm_eq_abs]
        calc |C2_ξ q| * ‖direction q.1‖ ≤ ‖q.2‖ * 1 :=
              mul_le_mul (C2_abs_ξ_le q) (C2_norm_direction_le _) (norm_nonneg _) (norm_nonneg _)
          _ = ‖q.2‖ := mul_one _
    _ = 2 * ‖q.2‖ := by ring

lemma C2_ρ_nonneg (q : Vec n × Vec n) : 0 ≤ C2_ρ q := norm_nonneg _

/-- Gaussian measure of a proper subspace vanishes (copied from Theorem 1.1). -/
lemma C2_gaussVec_submodule_eq_zero (W : Submodule ℝ (Vec n)) (hW : W ≠ ⊤) :
    gaussVec n (W : Set (Vec n)) = 0 := by
  have hperp : Wᗮ ≠ ⊥ := by
    rwa [Ne, Submodule.orthogonal_eq_bot_iff]
  obtain ⟨v, hv, hv0⟩ := Submodule.ne_bot_iff _ |>.mp hperp
  set L : StrongDual ℝ (Vec n) := innerSL ℝ v
  have hsub : (W : Set (Vec n)) ⊆ L ⁻¹' {0} := by
    intro g hg
    simp only [Set.mem_preimage, Set.mem_singleton_iff, L, innerSL_apply_apply]
    exact (Submodule.mem_orthogonal' W v).mp hv g hg
  refine measure_mono_null hsub ?_
  have hmap : (gaussVec n).map L =
      gaussianReal ((gaussVec n)[L]) (Var[L; gaussVec n]).toNNReal := by
    unfold gaussVec; exact IsGaussian.map_eq_gaussianReal L
  have hvar : Var[L; gaussVec n] = ‖v‖ ^ 2 := by
    unfold gaussVec; rw [variance_dual_stdGaussian]; simp [L]
  rw [← Measure.map_apply L.measurable (measurableSet_singleton 0), hmap, hvar]
  have : (‖v‖ ^ 2 : ℝ).toNNReal ≠ 0 := by
    have : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    positivity
  have := nullSingletonClass_gaussianReal (μ := (gaussVec n)[L]) this
  exact measure_singleton 0

lemma C2_finrank_vec : Module.finrank ℝ (Vec n) = n := finrank_euclideanSpace_fin

/-- a.s. `Z₁ ≠ 0` and `W ≠ 0` -/
lemma C2_ae_good (hn : 2 ≤ n) : ∀ᵐ q ∂(C2_μ2 n), q.1 ≠ 0 ∧ C2_W q ≠ 0 := by
  have hmeas : MeasurableSet {q : Vec n × Vec n | q.1 ≠ 0 ∧ C2_W q ≠ 0} :=
    ((measurableSet_singleton (0 : Vec n)).compl.preimage measurable_fst).inter
      ((measurableSet_singleton (0 : Vec n)).compl.preimage C2_measurable_W)
  unfold C2_μ2
  show ∀ᵐ q ∂((gaussVec n).prod (gaussVec n)), q ∈ {q : Vec n × Vec n | q.1 ≠ 0 ∧ C2_W q ≠ 0}
  rw [Measure.ae_prod_mem_iff_ae_ae_mem hmeas]
  have h0 : ∀ᵐ y ∂(gaussVec n), y ≠ 0 := by
    rw [ae_iff]
    have : {a : Vec n | ¬a ≠ 0} = ((⊥ : Submodule ℝ (Vec n)) : Set (Vec n)) := by
      ext a; simp
    rw [this]
    refine C2_gaussVec_submodule_eq_zero _ ?_
    intro h
    have h2 := congrArg (fun K : Submodule ℝ (Vec n) => Module.finrank ℝ K) h
    rw [finrank_bot, finrank_top, C2_finrank_vec] at h2
    omega
  filter_upwards [h0] with y hy
  rw [ae_iff]
  set x := direction y
  have hsub : {z : Vec n | ¬ ((y, z) ∈ {q : Vec n × Vec n | q.1 ≠ 0 ∧ C2_W q ≠ 0})} ⊆
      ((ℝ ∙ x : Submodule ℝ (Vec n)) : Set (Vec n)) := by
    intro z hz
    simp only [Set.mem_setOf_eq, not_and, not_not] at hz
    have hw := hz hy
    simp only [C2_W, C2_ξ, sub_eq_zero] at hw
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨_, hw.symm⟩
  refine measure_mono_null hsub (C2_gaussVec_submodule_eq_zero _ ?_)
  intro h
  have h2 := congrArg (fun K : Submodule ℝ (Vec n) => Module.finrank ℝ K) h
  rw [finrank_top, C2_finrank_vec] at h2
  have h3 : Module.finrank ℝ (ℝ ∙ x) ≤ 1 :=
    le_trans (finrank_span_le_card ({x} : Set (Vec n))) (by simp)
  omega

end C2Setup

section C2Indep

lemma C2_good_geom (q : Vec n × Vec n) (h1 : q.1 ≠ 0) (h2 : C2_W q ≠ 0) :
    ‖direction q.1‖ = 1 ∧ ‖Vdir (direction q.1) q.2‖ = 1 ∧
      inner ℝ (direction q.1) (Vdir (direction q.1) q.2) = 0 ∧
      q.2 = C2_ξ q • direction q.1 + C2_ρ q • Vdir (direction q.1) q.2 := by
  have hX := C2_norm_direction q.1 h1
  have hW : C2_W q = q.2 - C2_ξ q • direction q.1 := rfl
  have hρ : C2_ρ q ≠ 0 := norm_ne_zero_iff.mpr h2
  have hρV : C2_ρ q • Vdir (direction q.1) q.2 = C2_W q := by
    rw [C2_Vdir_eq]; unfold direction C2_ρ
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h2), one_smul]
  refine ⟨hX, ?_, ?_, ?_⟩
  · rw [C2_Vdir_eq]; exact C2_norm_direction _ h2
  · have hXW : inner ℝ (direction q.1) (C2_W q) = 0 := by
      rw [hW, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hX]
      simp [C2_ξ]
    have : inner ℝ (direction q.1) (C2_ρ q • Vdir (direction q.1) q.2) = 0 := by rw [hρV]; exact hXW
    rw [inner_smul_right] at this
    exact (mul_eq_zero.mp this).resolve_left hρ
  · rw [hρV, hW]; abel

lemma C2_integrable_norm_pow (N : ℕ) : Integrable (fun z : Vec n => (1 + ‖z‖) ^ N) (gaussVec n) := by
  have hk : ∀ k : ℕ, Integrable (fun z : Vec n => ‖z‖ ^ k) (gaussVec n) := by
    intro k
    have h : MemLp (id : Vec n → Vec n) k (gaussVec n) := by
      unfold gaussVec; exact IsGaussian.memLp_id _ _ (by simp)
    exact h.integrable_norm_pow'
  have : (fun z : Vec n => (1 + ‖z‖) ^ N) =
      fun z => ∑ k ∈ Finset.range (N + 1), ‖z‖ ^ k * 1 ^ (N - k) * (N.choose k : ℝ) := by
    funext z; rw [add_comm, add_pow]
  rw [this]
  exact integrable_finset_sum _ fun k _ => ((hk k).mul_const _).mul_const _

lemma C2_integrable_poly (f : Vec n × Vec n → ℝ) (hf : AEStronglyMeasurable f (C2_μ2 n)) (c : ℝ)
    (N : ℕ) (h : ∀ q, |f q| ≤ c * (1 + ‖q.2‖) ^ N) : Integrable f (C2_μ2 n) := by
  have hg : Integrable (fun q : Vec n × Vec n => c * (1 + ‖q.2‖) ^ N) (C2_μ2 n) := by
    have h1 : Integrable (fun z : Vec n => c * (1 + ‖z‖) ^ N) ((C2_μ2 n).map Prod.snd) := by
      unfold C2_μ2; rw [Measure.map_snd_prod]; simp
      exact (C2_integrable_norm_pow N).const_mul c
    exact (integrable_map_measure h1.aestronglyMeasurable measurable_snd.aemeasurable).mp h1
  exact hg.mono' hf (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact h q)

/-! equivariance -/

lemma C2_mvec_sub (U : Mat n) (a b : Vec n) : mvec U (a - b) = mvec U a - mvec U b := by
  simp [mvec, map_sub]

lemma C2_mvec_smul (U : Mat n) (c : ℝ) (a : Vec n) : mvec U (c • a) = c • mvec U a := by
  simp [mvec, map_smul]

lemma C2_norm_mvec {U : Mat n} (hU : IsOrth U) (v : Vec n) : ‖mvec U v‖ = ‖v‖ := by
  have h := hU.inner_mvec v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : (2:ℕ) ≠ 0)).mp h

lemma C2_direction_mvec {U : Mat n} (hU : IsOrth U) (y : Vec n) :
    direction (mvec U y) = mvec U (direction y) := by
  unfold direction; rw [C2_norm_mvec hU, C2_mvec_smul]

lemma C2_measurable_mvec_const (U : Mat n) : Measurable (mvec U) := by
  unfold mvec; exact (LinearMap.continuous_of_finiteDimensional _).measurable

lemma C2_μ2_map {U : Mat n} (hU : IsOrth U) :
    (C2_μ2 n).map (fun q => (mvec U q.1, mvec U q.2)) = C2_μ2 n := by
  unfold C2_μ2
  have := Measure.map_prod_map (gaussVec n) (gaussVec n) (C2_measurable_mvec_const U)
    (C2_measurable_mvec_const U)
  rw [gaussVec_map_mvec hU] at this
  conv_rhs => rw [this]
  rfl

/-- the map `q ↦ ((ξ, ρ), (X, V))` -/
noncomputable def C2_Φ (q : Vec n × Vec n) : (ℝ × ℝ) × (Vec n × Vec n) :=
  ((C2_ξ q, C2_ρ q), (direction q.1, Vdir (direction q.1) q.2))

lemma C2_measurable_Φ : Measurable (C2_Φ : Vec n × Vec n → _) :=
  (C2_measurable_ξ.prodMk C2_measurable_ρ).prodMk (C2_measurable_X.prodMk C2_measurable_V)

lemma C2_Φ_equiv {U : Mat n} (hU : IsOrth U) (q : Vec n × Vec n) :
    C2_Φ (mvec U q.1, mvec U q.2) = ((C2_Φ q).1, actFr U (C2_Φ q).2) := by
  have hξ : C2_ξ (mvec U q.1, mvec U q.2) = C2_ξ q := by
    unfold C2_ξ; simp only; rw [C2_direction_mvec hU, hU.inner_mvec]
  have hW : C2_W (mvec U q.1, mvec U q.2) = mvec U (C2_W q) := by
    unfold C2_W; rw [hξ]; simp only
    rw [C2_direction_mvec hU, C2_mvec_sub, C2_mvec_smul]
  have hV : Vdir (direction (mvec U q.1)) (mvec U q.2) = mvec U (Vdir (direction q.1) q.2) := by
    show direction (C2_W (mvec U q.1, mvec U q.2)) = mvec U (direction (C2_W q))
    rw [hW, C2_direction_mvec hU]
  have hρ : C2_ρ (mvec U q.1, mvec U q.2) = C2_ρ q := by
    unfold C2_ρ; rw [hW, C2_norm_mvec hU]
  unfold C2_Φ actFr
  dsimp only
  rw [hξ, hρ, hV, C2_direction_mvec hU]

/-- the orthonormal-frame set (measurable superset of the orbit) -/
lemma C2_ae_frame (hn : 2 ≤ n) :
    ∀ᵐ p ∂((C2_μ2 n).map C2_Φ), ∃ R : Mat n, IsOrth R ∧ p.2 = actFr R (ee n 0, ee n 1) := by
  set O : Set ((ℝ × ℝ) × (Vec n × Vec n)) :=
    {p | ‖p.2.1‖ = 1 ∧ ‖p.2.2‖ = 1 ∧ inner ℝ p.2.1 p.2.2 = 0}
  have hO : MeasurableSet O := by
    refine (measurableSet_eq_fun ?_ measurable_const).inter
      ((measurableSet_eq_fun ?_ measurable_const).inter (measurableSet_eq_fun ?_ measurable_const))
    · exact (measurable_fst.comp measurable_snd).norm
    · exact (measurable_snd.comp measurable_snd).norm
    · exact (measurable_fst.comp measurable_snd).inner (measurable_snd.comp measurable_snd)
  have h1 : ∀ᵐ p ∂((C2_μ2 n).map C2_Φ), p ∈ O := by
    refine (ae_map_iff (p := fun p => p ∈ O) C2_measurable_Φ.aemeasurable hO).mpr ?_
    filter_upwards [C2_ae_good hn] with q hq
    obtain ⟨h1, h2, h3, -⟩ := C2_good_geom q hq.1 hq.2
    exact ⟨h1, h2, h3⟩
  filter_upwards [h1] with p hp
  obtain ⟨R, hR, hR'⟩ := exists_orth_frame hn p.2.1 p.2.2 hp.1 hp.2.1 hp.2.2
  exact ⟨R, hR, hR'⟩

lemma C2_Φ_inv {U : Mat n} (hU : IsOrth U) :
    ((C2_μ2 n).map C2_Φ).map (fun p : (ℝ × ℝ) × (Vec n × Vec n) => (p.1, actFr U p.2)) =
      (C2_μ2 n).map C2_Φ := by
  have hm : Measurable (fun p : (ℝ × ℝ) × (Vec n × Vec n) => (p.1, actFr U p.2)) := by
    have h1 : Measurable (actFr U) := by
      unfold actFr
      exact ((C2_measurable_mvec_const U).comp measurable_fst).prodMk
        ((C2_measurable_mvec_const U).comp measurable_snd)
    exact measurable_fst.prodMk (h1.comp measurable_snd)
  have hU2 : Measurable (fun q : Vec n × Vec n => (mvec U q.1, mvec U q.2)) :=
    ((C2_measurable_mvec_const U).comp measurable_fst).prodMk
      ((C2_measurable_mvec_const U).comp measurable_snd)
  rw [Measure.map_map hm C2_measurable_Φ]
  have : ((fun p : (ℝ × ℝ) × (Vec n × Vec n) => (p.1, actFr U p.2)) ∘ C2_Φ) =
      C2_Φ ∘ (fun q : Vec n × Vec n => (mvec U q.1, mvec U q.2)) := by
    funext q
    exact (C2_Φ_equiv hU q).symm
  rw [this, ← Measure.map_map C2_measurable_Φ hU2, C2_μ2_map hU]

lemma C2_law_prod (hn : 2 ≤ n) :
    (C2_μ2 n).map C2_Φ =
      (((C2_μ2 n).map C2_Φ).map Prod.fst).prod (((C2_μ2 n).map C2_Φ).map Prod.snd) := by
  have : IsProbabilityMeasure ((C2_μ2 n).map C2_Φ) :=
    Measure.isProbabilityMeasure_map C2_measurable_Φ.aemeasurable
  exact core_prod (T := ℝ × ℝ) (S := Vec n × Vec n) actFr measurable_actFr
    (fun U R _ _ s => actFr_mul U R s) ((C2_μ2 n).map C2_Φ) (fun U hU => C2_Φ_inv hU)
    (ee n 0, ee n 1) (C2_ae_frame hn)

/-- independence of `(ξ, ρ)` and `(X, V)` -/
lemma C2_indep (hn : 2 ≤ n) (F : ℝ × ℝ → ℝ) (H : Vec n × Vec n → ℝ) (hF : Measurable F)
    (hH : Measurable H) :
    ∫ q, F (C2_ξ q, C2_ρ q) * H (direction q.1, Vdir (direction q.1) q.2) ∂(C2_μ2 n) =
      (∫ q, F (C2_ξ q, C2_ρ q) ∂(C2_μ2 n)) *
        ∫ q, H (direction q.1, Vdir (direction q.1) q.2) ∂(C2_μ2 n) := by
  have h1 : ∫ q, F (C2_ξ q, C2_ρ q) * H (direction q.1, Vdir (direction q.1) q.2) ∂(C2_μ2 n) =
      ∫ p, F p.1 * H p.2 ∂((C2_μ2 n).map C2_Φ) := by
    have hm : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (Vec n × Vec n) => F p.1 * H p.2)
        ((C2_μ2 n).map C2_Φ) :=
      ((hF.comp measurable_fst).mul (hH.comp measurable_snd)).aestronglyMeasurable
    exact (integral_map C2_measurable_Φ.aemeasurable hm).symm
  have h2 : ∫ q, F (C2_ξ q, C2_ρ q) ∂(C2_μ2 n) =
      ∫ x, F x ∂(((C2_μ2 n).map C2_Φ).map Prod.fst) := by
    rw [Measure.map_map measurable_fst C2_measurable_Φ,
      integral_map (measurable_fst.comp C2_measurable_Φ).aemeasurable hF.aestronglyMeasurable]; rfl
  have h3 : ∫ q, H (direction q.1, Vdir (direction q.1) q.2) ∂(C2_μ2 n) =
      ∫ x, H x ∂(((C2_μ2 n).map C2_Φ).map Prod.snd) := by
    rw [Measure.map_map measurable_snd C2_measurable_Φ,
      integral_map (measurable_snd.comp C2_measurable_Φ).aemeasurable hH.aestronglyMeasurable]; rfl
  rw [h1, h2, h3]
  conv_lhs => rw [C2_law_prod hn]
  exact integral_prod_mul (L := ℝ) F H

end C2Indep

section C2Moments

/-- `G(x) = 𝔼 ⟨x,Z⟩^i |Z - ⟨x,Z⟩x|^l` -/
noncomputable def C2_G (x : Vec n) (i l : ℕ) : ℝ :=
  ∫ z, inner ℝ x z ^ i * ‖z - inner ℝ x z • x‖ ^ l ∂(gaussVec n)

lemma C2_G_rot (hn : 1 ≤ n) (x : Vec n) (hx : ‖x‖ = 1) (i l : ℕ) :
    C2_G x i l = C2_G (ee n 0) i l := by
  obtain ⟨R, hR, rfl⟩ := exists_orth_vec hn x hx
  unfold C2_G
  conv_lhs => rw [← gaussVec_map_mvec hR]
  rw [integral_map (C2_measurable_mvec_const R).aemeasurable (by
    apply Continuous.aestronglyMeasurable; fun_prop)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [hR.inner_mvec, ← C2_mvec_smul, ← C2_mvec_sub, C2_norm_mvec hR]

lemma C2_ee_zero_apply (n' : ℕ) (j : Fin (n' + 1)) :
    ee (n' + 1) 0 j = if j = 0 then 1 else 0 := by
  unfold ee
  rw [dif_pos (Nat.succ_pos n')]
  simp

lemma C2_split_point (n' : ℕ) (a : ℝ) (b : Fin n' → ℝ) (i l : ℕ) :
    inner ℝ (ee (n' + 1) 0) (WithLp.toLp 2 (Fin.cons a b : Fin (n' + 1) → ℝ)) ^ i *
      ‖WithLp.toLp 2 (Fin.cons a b : Fin (n' + 1) → ℝ) -
        inner ℝ (ee (n' + 1) 0) (WithLp.toLp 2 (Fin.cons a b : Fin (n' + 1) → ℝ)) •
          ee (n' + 1) 0‖ ^ l =
      a ^ i * ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n'))‖ ^ l := by
  have hin : inner ℝ (ee (n' + 1) 0) (WithLp.toLp 2 (Fin.cons a b : Fin (n' + 1) → ℝ)) = a := by
    unfold ee; rw [dif_pos (Nat.succ_pos n')]
    rw [EuclideanSpace.inner_single_left]; simp
  rw [hin]
  congr 2
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [Fin.sum_univ_succ]
  simp [C2_ee_zero_apply, Fin.succ_ne_zero]

lemma C2_G_split_aux (n' : ℕ) (i l : ℕ) :
    C2_G (ee (n' + 1) 0) i l = (∫ x, x ^ i ∂(gaussianReal 0 1)) *
      ∫ b, ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n'))‖ ^ l
        ∂(Measure.pi fun _ : Fin n' => gaussianReal 0 1) := by
  unfold C2_G gaussVec
  rw [← map_pi_eq_stdGaussian]
  rw [integral_map (by fun_prop) (by apply Continuous.aestronglyMeasurable; fun_prop)]
  rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n' + 1) => gaussianReal 0 1) 0).symm).integral_comp']
  have he : ∀ y : ℝ × (Fin n' → ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) => ℝ) 0).symm y = Fin.cons y.1 y.2 := by
    intro y; ext1 j
    refine Fin.cases ?_ ?_ j
    · simp
    · intro j; simp
  simp_rw [he, C2_split_point]
  exact integral_prod_mul (L := ℝ) (fun x : ℝ => x ^ i)
    (fun b : Fin n' → ℝ => ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n'))‖ ^ l)

lemma C2_G_split (hn : 1 ≤ n) (i l : ℕ) :
    C2_G (ee n 0) i l = (∫ x, x ^ i ∂(gaussianReal 0 1)) * C2_G (ee n 0) 0 l := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [C2_G_split_aux, C2_G_split_aux]
  simp

end C2Moments

section C2Main
open MvPolynomial

lemma C2_ae_ne_zero (hn : 1 ≤ n) : ∀ᵐ y ∂(gaussVec n), y ≠ 0 := by
  rw [ae_iff]
  have : {a : Vec n | ¬a ≠ 0} = ((⊥ : Submodule ℝ (Vec n)) : Set (Vec n)) := by
    ext a; simp
  rw [this]
  refine C2_gaussVec_submodule_eq_zero _ ?_
  intro h
  have h2 := congrArg (fun K : Submodule ℝ (Vec n) => Module.finrank ℝ K) h
  rw [finrank_bot, finrank_top, C2_finrank_vec] at h2
  omega

lemma C2_integrable_mom (i l : ℕ) :
    Integrable (fun q : Vec n × Vec n => C2_ξ q ^ i * C2_ρ q ^ l) (C2_μ2 n) := by
  refine C2_integrable_poly _ ((C2_measurable_ξ.pow_const i).mul
    (C2_measurable_ρ.pow_const l)).aestronglyMeasurable (2 ^ l) (i + l) fun q => ?_
  have h1 : |C2_ξ q| ≤ 1 + ‖q.2‖ := (C2_abs_ξ_le q).trans (by linarith)
  have h2 : C2_ρ q ≤ 2 * (1 + ‖q.2‖) := (C2_ρ_le q).trans (by linarith [norm_nonneg q.2])
  rw [abs_mul, abs_pow, abs_pow, abs_of_nonneg (C2_ρ_nonneg q), pow_add]
  calc |C2_ξ q| ^ i * C2_ρ q ^ l ≤ (1 + ‖q.2‖) ^ i * (2 * (1 + ‖q.2‖)) ^ l :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 i)
          (pow_le_pow_left₀ (C2_ρ_nonneg q) h2 l) (pow_nonneg (C2_ρ_nonneg q) _)
          (pow_nonneg (by linarith [norm_nonneg q.2]) _)
    _ = 2 ^ l * ((1 + ‖q.2‖) ^ i * (1 + ‖q.2‖) ^ l) := by rw [mul_pow]; ring

lemma C2_mom_eq_G (hn : 1 ≤ n) (i l : ℕ) :
    ∫ q, C2_ξ q ^ i * C2_ρ q ^ l ∂(C2_μ2 n) = C2_G (ee n 0) i l := by
  have hint := C2_integrable_mom (n := n) i l
  unfold C2_μ2 at hint ⊢
  rw [integral_prod _ hint]
  have : ∀ᵐ y ∂(gaussVec n), ∫ z, C2_ξ (y, z) ^ i * C2_ρ (y, z) ^ l ∂(gaussVec n) =
      C2_G (ee n 0) i l := by
    filter_upwards [C2_ae_ne_zero hn] with y hy
    rw [← C2_G_rot hn (direction y) (C2_norm_direction y hy)]
    rfl
  rw [integral_congr_ae this]
  simp

lemma C2_xi_rho_mom (hn : 2 ≤ n) (i l : ℕ) :
    ∫ q, C2_ξ q ^ i * C2_ρ q ^ l ∂(C2_μ2 n) = (∫ x, x ^ i ∂(gaussianReal 0 1)) * rhoMom n l := by
  have h1 : rhoMom n l = ∫ q, C2_ξ q ^ 0 * C2_ρ q ^ l ∂(C2_μ2 n) := by
    simp only [pow_zero, one_mul]; rfl
  rw [h1, C2_mom_eq_G (by omega), C2_mom_eq_G (by omega), C2_G_split (by omega)]

lemma rhoMom_zero : rhoMom n 0 = 1 := by
  unfold rhoMom; simp

lemma rhoMom_pos (hn : 2 ≤ n) (l : ℕ) : 0 < rhoMom n l := by
  have hint : Integrable (fun q : Vec n × Vec n => C2_ρ q ^ l) (C2_μ2 n) := by
    simpa using C2_integrable_mom (n := n) 0 l
  have hpos : ∀ᵐ q ∂(C2_μ2 n), 0 < C2_ρ q ^ l := by
    filter_upwards [C2_ae_good hn] with q hq
    exact pow_pos (norm_pos_iff.mpr hq.2) l
  show 0 < ∫ q, C2_ρ q ^ l ∂(C2_μ2 n)
  rw [integral_pos_iff_support_of_nonneg (fun q => pow_nonneg (C2_ρ_nonneg q) l) hint,
    pos_iff_ne_zero]
  intro h0
  have h1 : ∀ᵐ q ∂(C2_μ2 n), q ∉ Function.support (fun q => C2_ρ q ^ l) :=
    measure_eq_zero_iff_ae_notMem.mp h0
  have h2 : ∀ᵐ q ∂(C2_μ2 n), False := by
    filter_upwards [h1, hpos] with q h1 h2
    exact h1 (ne_of_gt h2)
  rw [ae_iff] at h2
  simp at h2

end C2Main

section C2Final
open MvPolynomial

lemma C2_measurable_evalp (p : MvPolynomial (Fin n) ℝ) :
    Measurable (fun w : Vec n => eval (fun i => w i) p) := by
  refine (MvPolynomial.continuous_eval p).comp ?_ |>.measurable
  exact continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i

lemma C2_meas_aff (a : ℝ) : Measurable (fun q : Vec n × Vec n => a • direction q.1 + q.2) :=
  (C2_measurable_X.const_smul a).add measurable_snd

lemma C2_meas_E1 (p : MvPolynomial (Fin n) ℝ) (ψ : Vec n → ℝ) (hψ : Measurable ψ) (a : ℝ) :
    Measurable (fun q : Vec n × Vec n =>
      ψ (direction q.1) * eval (fun i => (a • direction q.1 + q.2) i) p) :=
  (hψ.comp C2_measurable_X).mul ((C2_measurable_evalp p).comp (C2_meas_aff a))

lemma C2_E1 (p : MvPolynomial (Fin n) ℝ) (m : ℕ) (hp : p.IsHomogeneous m)
    (hΔ : laplacianPoly p = 0) (ψ : Vec n → ℝ) (hψ : Measurable ψ) (C : ℝ)
    (hψb : ∀ x, |ψ x| ≤ C) (a : ℝ) :
    ∫ q, ψ (direction q.1) * eval (fun i => (a • direction q.1 + q.2) i) p ∂(C2_μ2 n) =
      a ^ m * ∫ y, ψ (direction y) * eval (fun i => direction y i) p ∂(gaussVec n) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hψb 0)
  obtain ⟨c, hc, hg⟩ := C2_eval_growth p
  have hint : Integrable (fun q : Vec n × Vec n =>
      ψ (direction q.1) * eval (fun i => (a • direction q.1 + q.2) i) p) (C2_μ2 n) := by
    refine C2_integrable_poly _ ?_ (C * c * (1 + |a|) ^ p.totalDegree) p.totalDegree fun q => ?_
    · exact (C2_meas_E1 p ψ hψ a).aestronglyMeasurable
    · rw [abs_mul]
      have h1 : 1 + ‖a • direction q.1 + q.2‖ ≤ (1 + |a|) * (1 + ‖q.2‖) := by
        have : ‖a • direction q.1 + q.2‖ ≤ |a| + ‖q.2‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
          have := C2_norm_direction_le q.1
          nlinarith [abs_nonneg a]
        nlinarith [abs_nonneg a, norm_nonneg q.2]
      calc |ψ (direction q.1)| * |eval (fun i => (a • direction q.1 + q.2) i) p|
          ≤ C * (c * (1 + ‖a • direction q.1 + q.2‖) ^ p.totalDegree) :=
            mul_le_mul (hψb _) (hg _) (abs_nonneg _) hC
        _ ≤ C * (c * ((1 + |a|) * (1 + ‖q.2‖)) ^ p.totalDegree) := by
            gcongr
        _ = C * c * (1 + |a|) ^ p.totalDegree * (1 + ‖q.2‖) ^ p.totalDegree := by
            rw [mul_pow]; ring
  unfold C2_μ2 at hint ⊢
  rw [integral_prod _ hint]
  have h2 : ∀ y : Vec n, ∫ z, ψ (direction y) * eval (fun i => (a • direction y + z) i) p
      ∂(gaussVec n) = a ^ m * (ψ (direction y) * eval (fun i => direction y i) p) := by
    intro y
    rw [integral_const_mul, gauss_mean_value p hΔ (a • direction y), C2_eval_smul p m hp]
    ring
  simp_rw [h2]
  exact integral_const_mul _ _

lemma C2_meas_mom (a : ℝ) (r l : ℕ) :
    Measurable (fun q : Vec n × Vec n => (a + C2_ξ q) ^ r * C2_ρ q ^ l) := by
  have h1 : Measurable (fun q : Vec n × Vec n => a + C2_ξ q) := C2_measurable_ξ.const_add a
  exact (h1.pow_const r).mul (C2_measurable_ρ.pow_const l)

lemma C2_measurable_coord (i : Fin n) : Measurable (fun x : Vec n => x i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable

lemma C2_meas_Q_comp (p : MvPolynomial (Fin n) ℝ) (m l : ℕ) {α : Type*} [MeasurableSpace α]
    (f g : α → Vec n) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun q => C2_Q p m l (f q) (g q)) := by
  unfold C2_Q
  refine (MvPolynomial.continuous_eval _).measurable.comp ?_
  refine measurable_pi_lambda _ fun j => ?_
  cases j with
  | inl i => exact (C2_measurable_coord i).comp hf
  | inr i => exact (C2_measurable_coord i).comp hg

lemma C2_meas_Q (p : MvPolynomial (Fin n) ℝ) (m l : ℕ) :
    Measurable (fun q : Vec n × Vec n => C2_Q p m l (direction q.1) (Vdir (direction q.1) q.2)) :=
  C2_meas_Q_comp p m l (fun q : Vec n × Vec n => direction q.1)
    (fun q : Vec n × Vec n => Vdir (direction q.1) q.2) C2_measurable_X C2_measurable_V

lemma C2_meas_ψQ (p : MvPolynomial (Fin n) ℝ) (m l : ℕ) (ψ : Vec n → ℝ) (hψ : Measurable ψ) :
    Measurable (fun q : Vec n × Vec n =>
      ψ (direction q.1) * C2_Q p m l (direction q.1) (Vdir (direction q.1) q.2)) :=
  (hψ.comp C2_measurable_X).mul (C2_meas_Q p m l)

lemma C2_meas_F (a : ℝ) (r l : ℕ) : Measurable (fun x : ℝ × ℝ => (a + x.1) ^ r * x.2 ^ l) := by
  have h1 : Measurable (fun x : ℝ × ℝ => a + x.1) := measurable_fst.const_add a
  exact (h1.pow_const r).mul (measurable_snd.pow_const l)

lemma C2_meas_H (p : MvPolynomial (Fin n) ℝ) (m l : ℕ) (ψ : Vec n → ℝ) (hψ : Measurable ψ) :
    Measurable (fun v : Vec n × Vec n => ψ v.1 * C2_Q p m l v.1 v.2) :=
  (hψ.comp measurable_fst).mul (C2_meas_Q_comp p m l (fun v : Vec n × Vec n => v.1)
    (fun v : Vec n × Vec n => v.2) measurable_fst measurable_snd)

/-- the key polynomial identity -/
lemma C2_key (hn : 2 ≤ n) (p : MvPolynomial (Fin n) ℝ) (m : ℕ) (hp : p.IsHomogeneous m)
    (hΔ : laplacianPoly p = 0) (ψ : Vec n → ℝ) (hψ : Measurable ψ) (C : ℝ)
    (hψb : ∀ x, |ψ x| ≤ C) (a : ℝ) :
    ∑ l ∈ Finset.range (m + 1),
      (∑ i ∈ Finset.range (m - l + 1), ((m - l).choose i : ℝ) * a ^ (m - l - i) *
        (∫ x, x ^ i ∂(gaussianReal 0 1))) * rhoMom n l *
        (∫ q, ψ (direction q.1) * C2_Q p m l (direction q.1) (Vdir (direction q.1) q.2)
          ∂(C2_μ2 n)) =
      a ^ m * ∫ y, ψ (direction y) * eval (fun i => direction y i) p ∂(gaussVec n) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hψb 0)
  rw [← C2_E1 p m hp hΔ ψ hψ C hψb a]
  -- decompose the integrand a.e.
  have hdec : ∀ᵐ q ∂(C2_μ2 n), ψ (direction q.1) * eval (fun i => (a • direction q.1 + q.2) i) p
      = ∑ l ∈ Finset.range (m + 1), ((a + C2_ξ q) ^ (m - l) * C2_ρ q ^ l) *
          (ψ (direction q.1) * C2_Q p m l (direction q.1) (Vdir (direction q.1) q.2)) := by
    filter_upwards [C2_ae_good hn] with q hq
    obtain ⟨-, -, -, h4⟩ := C2_good_geom q hq.1 hq.2
    have : a • direction q.1 + q.2 =
        (a + C2_ξ q) • direction q.1 + C2_ρ q • Vdir (direction q.1) q.2 := by
      conv_lhs => rw [h4]
      rw [add_smul]; abel
    rw [this, C2_expand p m hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [integral_congr_ae hdec]
  have hint : ∀ l ∈ Finset.range (m + 1), Integrable (fun q : Vec n × Vec n =>
      ((a + C2_ξ q) ^ (m - l) * C2_ρ q ^ l) *
        (ψ (direction q.1) * C2_Q p m l (direction q.1) (Vdir (direction q.1) q.2))) (C2_μ2 n) := by
    intro l _
    obtain ⟨cQ, hcQ, hQ⟩ := C2_Q_bound p m l
    refine C2_integrable_poly _ ?_ ((1 + |a|) ^ (m - l) * 2 ^ l * (C * cQ)) (m - l + l)
      fun q => ?_
    · exact ((C2_meas_mom a (m - l) l).mul (C2_meas_ψQ p m l ψ hψ)).aestronglyMeasurable
    · have h1 : |a + C2_ξ q| ≤ (1 + |a|) * (1 + ‖q.2‖) := by
        have := C2_abs_ξ_le q
        have := abs_add_le a (C2_ξ q)
        nlinarith [abs_nonneg a, norm_nonneg q.2]
      have h2 : C2_ρ q ≤ 2 * (1 + ‖q.2‖) := (C2_ρ_le q).trans (by linarith [norm_nonneg q.2])
      have h3 : |ψ (direction q.1) * C2_Q p m l (direction q.1) (Vdir (direction q.1) q.2)| ≤
          C * cQ := by
        rw [abs_mul]
        exact mul_le_mul (hψb _) (hQ _ _ (C2_norm_direction_le _)
          (by rw [C2_Vdir_eq]; exact C2_norm_direction_le _)) (abs_nonneg _) hC
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (C2_ρ_nonneg q)]
      calc |a + C2_ξ q| ^ (m - l) * C2_ρ q ^ l *
            |ψ (direction q.1) * C2_Q p m l (direction q.1) (Vdir (direction q.1) q.2)|
          ≤ ((1 + |a|) * (1 + ‖q.2‖)) ^ (m - l) * (2 * (1 + ‖q.2‖)) ^ l * (C * cQ) := by
            have := C2_ρ_nonneg q
            gcongr
        _ = (1 + |a|) ^ (m - l) * 2 ^ l * (C * cQ) * (1 + ‖q.2‖) ^ (m - l + l) := by
            rw [mul_pow, mul_pow, pow_add]; ring
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun l _ => ?_
  -- independence
  have hind := C2_indep hn (fun r : ℝ × ℝ => (a + r.1) ^ (m - l) * r.2 ^ l)
    (fun v : Vec n × Vec n => ψ v.1 * C2_Q p m l v.1 v.2)
    (C2_meas_F a (m - l) l) (C2_meas_H p m l ψ hψ)
  simp only at hind
  rw [hind]
  congr 1
  -- moments
  have hexp : ∀ q : Vec n × Vec n, (a + C2_ξ q) ^ (m - l) * C2_ρ q ^ l =
      ∑ i ∈ Finset.range (m - l + 1), ((m - l).choose i : ℝ) * a ^ (m - l - i) *
        (C2_ξ q ^ i * C2_ρ q ^ l) := by
    intro q
    rw [add_comm, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun i _ => (C2_integrable_mom i l).const_mul _), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, C2_xi_rho_mom hn]
  ring

lemma C2_reindex (m : ℕ) (f : ℕ → ℝ) (hf : ∀ l, ¬ Even l → f l = 0) :
    ∑ l ∈ Finset.range (m + 1), f l = ∑ j ∈ Finset.range (m / 2 + 1), f (2 * j) := by
  have hsub : (Finset.range (m / 2 + 1)).image (fun j => 2 * j) ⊆ Finset.range (m + 1) := by
    intro l hl
    simp only [Finset.mem_image, Finset.mem_range] at hl ⊢
    obtain ⟨j, hj, rfl⟩ := hl
    omega
  rw [← Finset.sum_subset hsub, Finset.sum_image (fun a _ b _ h => by omega)]
  intro l hl hl'
  apply hf
  rintro ⟨j, rfl⟩
  apply hl'
  simp only [Finset.mem_image, Finset.mem_range] at hl ⊢
  exact ⟨j, by omega, by ring⟩

theorem eigen_avg (hn : 2 ≤ n) (m : ℕ) (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous m)
    (hΔ : laplacianPoly p = 0) (ψ : Vec n → ℝ) (hψ : Measurable ψ) (C : ℝ)
    (hψb : ∀ x, |ψ x| ≤ C) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ q, ψ (direction q.1) *
        MvPolynomial.eval (fun i => smooth t (direction q.1) q.2 i) p
          ∂((gaussVec n).prod (gaussVec n)) =
      gfun n m t * ∫ y, ψ (direction y) * MvPolynomial.eval (fun i => direction y i) p
        ∂(gaussVec n) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hψb 0)
  set e : ℕ → ℝ := fun l => ∫ q, ψ (direction q.1) *
    C2_Q p m l (direction q.1) (Vdir (direction q.1) q.2) ∂(C2_μ2 n) with he_def
  set E0 := ∫ y, ψ (direction y) * eval (fun i => direction y i) p ∂(gaussVec n)
  have hintQ : ∀ l, Integrable (fun q : Vec n × Vec n => ψ (direction q.1) *
      C2_Q p m l (direction q.1) (Vdir (direction q.1) q.2)) (C2_μ2 n) := by
    intro l
    obtain ⟨cQ, hcQ, hQ⟩ := C2_Q_bound p m l
    refine C2_integrable_poly _ (C2_meas_ψQ p m l ψ hψ).aestronglyMeasurable
      (C * cQ) 0 fun q => ?_
    rw [pow_zero, mul_one, abs_mul]
    exact mul_le_mul (hψb _) (hQ _ _ (C2_norm_direction_le _)
      (by rw [C2_Vdir_eq]; exact C2_norm_direction_le _)) (abs_nonneg _) hC
  -- e 0 = E0
  have he0 : e 0 = E0 := by
    simp only [he_def, C2_Q_zero p m hp]
    unfold C2_μ2
    rw [integral_fun_fst (f := fun y : Vec n => ψ (direction y) * eval (fun i => direction y i) p)]
    simp
    rfl
  -- triangular solution
  have hsol := tri_solve m (fun i => ∫ x, x ^ i ∂(gaussianReal 0 1)) (rhoMom n) e
    (fun i => gauss_moment i) rhoMom_zero (rhoMom_pos hn)
    (fun a => by rw [he0]; exact C2_key hn p m hp hΔ ψ hψ C hψb a)
  -- expand the left side
  have hL : ∫ q, ψ (direction q.1) *
        MvPolynomial.eval (fun i => smooth t (direction q.1) q.2 i) p
          ∂((gaussVec n).prod (gaussVec n)) =
      ∑ l ∈ Finset.range (m + 1), t ^ (m - l) * Real.sqrt (1 - t ^ 2) ^ l * e l := by
    have h1 : ∀ q : Vec n × Vec n, ψ (direction q.1) *
        MvPolynomial.eval (fun i => smooth t (direction q.1) q.2 i) p =
        ∑ l ∈ Finset.range (m + 1), t ^ (m - l) * Real.sqrt (1 - t ^ 2) ^ l *
          (ψ (direction q.1) * C2_Q p m l (direction q.1) (Vdir (direction q.1) q.2)) := by
      intro q
      unfold smooth
      rw [C2_expand p m hp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [h1]
    change ∫ q, _ ∂(C2_μ2 n) = _
    rw [integral_finsetSum _ (fun l _ => (hintQ l).const_mul _)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul]
  rw [hL, ← he0]
  have hs2 : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  rw [Finset.sum_congr rfl (fun l hl => by
    rw [hsol l (by simp at hl; omega)])]
  rw [C2_reindex m]
  · unfold gfun
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    have hev : Even (2 * j) := even_two_mul j
    rw [if_pos hev, Nat.mul_div_cancel_left j (by norm_num : 0 < 2), pow_mul, hs2]
    unfold kap
    ring
  · intro l hl
    rw [if_neg hl]; ring

end C2Final
end VSPSqrt.L35Aux

namespace VSPSqrt.L35Aux

variable {n : ℕ}

/-! ## Module D -/

lemma D_measurable_starProj :
    Measurable (fun H : Submodule ℝ (Vec n) => H.starProjection) :=
  comap_measurable _

lemma D_measurable_starProj_perp :
    Measurable (fun H : Submodule ℝ (Vec n) => Hᗮ.starProjection) := by
  have : (fun H : Submodule ℝ (Vec n) => Hᗮ.starProjection) =
      fun H => 1 - H.starProjection := by
    funext H; exact Submodule.starProjection_orthogonal' H
  rw [this]
  exact measurable_const.sub D_measurable_starProj

lemma D_gaussVec_submodule_eq_zero (W : Submodule ℝ (Vec n)) (hW : W ≠ ⊤) :
    gaussVec n (W : Set (Vec n)) = 0 := by
  have hperp : Wᗮ ≠ ⊥ := by
    rwa [Ne, Submodule.orthogonal_eq_bot_iff]
  obtain ⟨v, hv, hv0⟩ := Submodule.ne_bot_iff _ |>.mp hperp
  set L : StrongDual ℝ (Vec n) := innerSL ℝ v
  have hsub : (W : Set (Vec n)) ⊆ L ⁻¹' {0} := by
    intro g hg
    simp only [Set.mem_preimage, Set.mem_singleton_iff, L, innerSL_apply_apply]
    exact (Submodule.mem_orthogonal' W v).mp hv g hg
  refine measure_mono_null hsub ?_
  have hmap : (gaussVec n).map L = gaussianReal ((gaussVec n)[L]) (Var[L; gaussVec n]).toNNReal := by
    unfold gaussVec; exact IsGaussian.map_eq_gaussianReal L
  have hvar : Var[L; gaussVec n] = ‖v‖ ^ 2 := by
    unfold gaussVec; rw [variance_dual_stdGaussian]; simp [L]
  rw [← Measure.map_apply L.measurable (measurableSet_singleton 0), hmap, hvar]
  have : (‖v‖ ^ 2 : ℝ).toNNReal ≠ 0 := by
    have : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    positivity
  have := nullSingletonClass_gaussianReal (μ := (gaussVec n)[L]) this
  exact measure_singleton 0


lemma D_measurableSet_notLI (k : ℕ) :
    MeasurableSet {G : Fin k → Vec n | ¬ LinearIndependent ℝ G} :=
  (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := Vec n) (ι := Fin k)).measurableSet.compl

lemma D_finrank_vec : Module.finrank ℝ (Vec n) = n := finrank_euclideanSpace_fin

lemma D_span_ne_top_of_lt {k : ℕ} (hk : k < n) (g : Fin k → Vec n) (hg : LinearIndependent ℝ g) :
    Submodule.span ℝ (Set.range g) ≠ ⊤ := by
  intro h
  have h1 := finrank_span_eq_card hg
  rw [h, finrank_top, D_finrank_vec, Fintype.card_fin] at h1
  omega

lemma D_ae_linearIndependent : ∀ k : ℕ, k ≤ n →
    ∀ᵐ G ∂(Measure.pi fun _ : Fin k => gaussVec n), LinearIndependent ℝ G := by
  intro k
  induction k with
  | zero =>
    intro _
    exact Filter.Eventually.of_forall fun G => linearIndependent_empty_type
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    rw [ae_iff] at ih' ⊢
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Vec n) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussVec n) 0
    set B := {G : Fin (k + 1) → Vec n | ¬ LinearIndependent ℝ G}
    set C := e.symm ⁻¹' B
    have hC : MeasurableSet C := e.symm.measurable (D_measurableSet_notLI (k + 1))
    have hB : B = e ⁻¹' C := by
      simp [C, Set.preimage_preimage]
    rw [hB, hmp.measure_preimage_equiv, Measure.prod_apply_symm hC]
    rw [lintegral_eq_zero_iff']
    · rw [Filter.EventuallyEq, ae_iff] at *
      refine measure_mono_null ?_ ih'
      intro g hg
      simp only [Set.mem_ofPred_eq, Pi.zero_apply] at hg ⊢
      intro hgi
      apply hg
      have hslice : (fun x => (x, g)) ⁻¹' C ⊆ (Submodule.span ℝ (Set.range g) : Set (Vec n)) := by
        intro a ha
        simp only [Set.mem_preimage, C, B, Set.mem_ofPred_eq] at ha
        have he : e.symm (a, g) = Fin.cons a g := by
          ext1 j
          refine Fin.cases ?_ ?_ j
          · simp [e]
          · intro j; simp [e]
        rw [he, linearIndependent_finCons] at ha
        by_contra hna
        exact ha ⟨hgi, hna⟩
      exact measure_mono_null hslice
        (D_gaussVec_submodule_eq_zero _ (D_span_ne_top_of_lt (by omega) g hgi))
    · exact (measurable_measure_prodMk_right hC).aemeasurable


/-- The Gram formula for the projection onto the span of `G`. -/
noncomputable def D_projFormula {k : ℕ} (G : Fin k → Vec n) : Vec n →L[ℝ] Vec n :=
  ∑ i, ∑ j, ((Matrix.gram ℝ G)⁻¹ i j) • (innerSL ℝ (G j)).smulRight (G i)

lemma D_projFormula_apply {k : ℕ} (G : Fin k → Vec n) (x : Vec n) :
    D_projFormula G x = ∑ i, ∑ j, ((Matrix.gram ℝ G)⁻¹ i j * inner ℝ (G j) x) • G i := by
  simp [D_projFormula, mul_smul]

lemma D_projFormula_eq {k : ℕ} (G : Fin k → Vec n) (hG : LinearIndependent ℝ G) :
    (Submodule.span ℝ (Set.range G)).starProjection = D_projFormula G := by
  have hdet : (Matrix.gram ℝ G).det ≠ 0 := (Matrix.det_gram_ne_zero_iff_linearIndependent).mpr hG
  have hmul : Matrix.gram ℝ G * (Matrix.gram ℝ G)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Ne.isUnit hdet)
  ext1 x
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [D_projFormula_apply]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨l, rfl⟩ := hw
      rw [inner_sub_left, D_projFormula_apply, sum_inner]
      simp_rw [sum_inner, inner_smul_left]
      have key : ∀ j, ∑ i, (Matrix.gram ℝ G)⁻¹ i j * inner ℝ (G i) (G l) =
          if l = j then 1 else 0 := by
        intro j
        have := congrFun (congrFun hmul l) j
        rw [Matrix.mul_apply, Matrix.one_apply] at this
        rw [← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.gram_apply, real_inner_comm (G l) (G i)]
        ring
      have : ∑ i, ∑ j, (starRingEnd ℝ) ((Matrix.gram ℝ G)⁻¹ i j * inner ℝ (G j) x) *
          inner ℝ (G i) (G l) = ∑ j, inner ℝ (G j) x * (if l = j then 1 else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← key j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [conj_trivial]
        ring
      rw [this]
      simp [real_inner_comm]
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]

lemma D_measurable_projFormula (k : ℕ) :
    Measurable (fun G : Fin k → Vec n => D_projFormula G) := by
  have hgram : Continuous (fun G : Fin k → Vec n => Matrix.gram ℝ G) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.gram_apply]
    exact (continuous_apply i).inner (continuous_apply j)
  have hinv : ∀ i j, Measurable (fun G : Fin k → Vec n => (Matrix.gram ℝ G)⁻¹ i j) := by
    intro i j
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact (hgram.matrix_det.measurable.inv).mul
      ((continuous_apply j).comp ((continuous_apply i).comp hgram.matrix_adjugate)).measurable
  unfold D_projFormula
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  refine (hinv i j).smul ?_
  apply Continuous.measurable
  have h1 : Continuous fun G : Fin k → Vec n => innerSL ℝ (G j) :=
    (innerSL ℝ).continuous.comp (continuous_apply j)
  exact (ContinuousLinearMap.smulRightL ℝ (Vec n) (Vec n)).continuous₂.comp₂ h1 (continuous_apply i)
    |>.congr fun G => rfl

/-- The span map. -/
noncomputable def D_spanMap {k : ℕ} (G : Fin k → Vec n) : Submodule ℝ (Vec n) :=
  Submodule.span ℝ (Set.range G)

lemma D_aemeasurable_spanMap (k : ℕ) (hk : k ≤ n) :
    AEMeasurable (fun G : Fin k → Vec n => D_spanMap G)
      (Measure.pi fun _ : Fin k => gaussVec n) := by
  classical
  let f' : (Fin k → Vec n) → Submodule ℝ (Vec n) :=
    fun G => if LinearIndependent ℝ G then D_spanMap G else ⊥
  have hsp : Measurable (fun G => (f' G).starProjection) := by
    have : (fun G => (f' G).starProjection) = fun G =>
        if LinearIndependent ℝ G then D_projFormula G else 0 := by
      funext G
      by_cases h : LinearIndependent ℝ G
      · simp only [f', if_pos h, D_spanMap]; exact D_projFormula_eq G h
      · simp only [f', if_neg h]; exact Submodule.starProjection_bot
    rw [this]
    exact Measurable.ite (D_measurableSet_notLI k).of_compl (D_measurable_projFormula k)
      measurable_const
  have hf' : Measurable f' := by
    rw [measurable_iff_comap_le]
    show MeasurableSpace.comap f' (MeasurableSpace.comap (fun H : Submodule ℝ (Vec n) =>
      H.starProjection) (borel _)) ≤ _
    rw [MeasurableSpace.comap_comp]
    exact measurable_iff_comap_le.mp hsp
  refine ⟨f', hf', ?_⟩
  filter_upwards [D_ae_linearIndependent k hk] with G hG
  simp [f', hG]

instance D_grassLaw_prob (n : ℕ) : IsProbabilityMeasure (grassLaw n) := by
  unfold grassLaw
  exact Measure.isProbabilityMeasure_map (D_aemeasurable_spanMap (n := n) (n / 2) (Nat.div_le_self _ _))


/-- Image of a subspace under an isometry. -/
noncomputable def D_mixMapU (U : Vec n ≃ₗᵢ[ℝ] Vec n) (H : Submodule ℝ (Vec n)) :
    Submodule ℝ (Vec n) :=
  H.map (U.toLinearEquiv : Vec n →ₗ[ℝ] Vec n)

lemma D_mix_starProj_mapU (U : Vec n ≃ₗᵢ[ℝ] Vec n) (H : Submodule ℝ (Vec n)) :
    (D_mixMapU U H).starProjection =
      (U.toContinuousLinearEquiv : Vec n →L[ℝ] Vec n).comp
        (H.starProjection.comp (U.symm.toContinuousLinearEquiv : Vec n →L[ℝ] Vec n)) := by
  ext1 x
  rw [D_mixMapU, Submodule.starProjection_map_apply]
  rfl

lemma D_mix_measurable_mapU (U : Vec n ≃ₗᵢ[ℝ] Vec n) : Measurable (D_mixMapU U) := by
  have hsp : Measurable (fun H => (D_mixMapU U H).starProjection) := by
    simp_rw [D_mix_starProj_mapU]
    have hc : Continuous (fun P : Vec n →L[ℝ] Vec n =>
        (U.toContinuousLinearEquiv : Vec n →L[ℝ] Vec n).comp
          (P.comp (U.symm.toContinuousLinearEquiv : Vec n →L[ℝ] Vec n))) :=
      continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
    exact hc.measurable.comp D_measurable_starProj
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap (D_mixMapU U) (MeasurableSpace.comap (fun H : Submodule ℝ (Vec n) =>
    H.starProjection) (borel _)) ≤ _
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp hsp

lemma D_mix_gauss_map (U : Vec n ≃ₗᵢ[ℝ] Vec n) : (gaussVec n).map U = gaussVec n := by
  unfold gaussVec; exact stdGaussian_map U

lemma D_mix_grass_inv (U : Vec n ≃ₗᵢ[ℝ] Vec n) : (grassLaw n).map (D_mixMapU U) = grassLaw n := by
  set π := Measure.pi fun _ : Fin (n / 2) => gaussVec n
  have hπ : π.map (fun G i => U (G i)) = π := by
    have := Measure.pi_map_pi (μ := fun _ : Fin (n / 2) => gaussVec n) (f := fun _ => (U : Vec n → Vec n))
      (hμ := fun _ => by rw [D_mix_gauss_map]; infer_instance)
      (fun _ => U.continuous.measurable.aemeasurable)
    rw [this]; simp_rw [D_mix_gauss_map]; rfl
  have hUG : Measurable (fun (G : Fin (n / 2) → Vec n) i => U (G i)) :=
    measurable_pi_lambda _ fun i => U.continuous.measurable.comp (measurable_pi_apply i)
  have hsp := D_aemeasurable_spanMap (n := n) (n / 2) (Nat.div_le_self _ _)
  unfold grassLaw
  change (π.map D_spanMap).map (D_mixMapU U) = π.map D_spanMap
  rw [AEMeasurable.map_map_of_aemeasurable (D_mix_measurable_mapU U).aemeasurable hsp]
  have hcomp : D_mixMapU U ∘ D_spanMap = D_spanMap ∘ (fun (G : Fin (n / 2) → Vec n) i => U (G i)) := by
    funext G
    simp only [Function.comp_apply, D_mixMapU, D_spanMap, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by rw [hπ]; exact hsp) hUG.aemeasurable, hπ]


lemma D_ae_grass (Q : Submodule ℝ (Vec n) → Prop) (hQ : MeasurableSet {H | Q H})
    (h : ∀ H : Submodule ℝ (Vec n), Module.finrank ℝ H = n / 2 → Q H) :
    ∀ᵐ H ∂(grassLaw n), Q H := by
  unfold grassLaw
  rw [ae_map_iff (f := fun g : Fin (n / 2) → Vec n => Submodule.span ℝ (Set.range g))
    (D_aemeasurable_spanMap (n := n) (n / 2) (Nat.div_le_self _ _)) hQ]
  filter_upwards [D_ae_linearIndependent (n := n) (n / 2) (Nat.div_le_self _ _)] with G hG
  apply h
  rw [finrank_span_eq_card hG]; simp


instance D_instBorelMat (n : ℕ) : BorelSpace (Mat n) :=
  inferInstanceAs (BorelSpace (Fin n → Fin n → ℝ))

section DGOE
open Complex


/-- Frobenius pairing. -/
def D_fr (X Y : Mat n) : ℝ := ∑ a, ∑ b, X a b * Y a b

lemma D_sum_tri (f : Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, f a b =
      ∑ a, ∑ b, (if a < b then f a b + f b a else if a = b then f a b else 0) := by
  have h1 : ∀ a b, f a b = (if a < b then f a b else 0) + (if a = b then f a b else 0) +
      (if b < a then f a b else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have h2 : ∑ a, ∑ b, (if b < a then f a b else 0) = ∑ a, ∑ b, (if a < b then f b a else 0) :=
    Finset.sum_comm
  have h3 : ∀ a b, (if a < b then f a b + f b a else if a = b then f a b else 0) =
      (if a < b then f a b else 0) + (if a = b then f a b else 0) +
      (if a < b then f b a else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne]
    · simp [h]
    · simp [h.ne', not_lt.2 h.le]
  simp_rw [h3]
  calc ∑ a, ∑ b, f a b = ∑ a, ∑ b, ((if a < b then f a b else 0) + (if a = b then f a b else 0) +
      (if b < a then f a b else 0)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h1 a b
    _ = _ := by simp only [Finset.sum_add_distrib, h2]

/-- coefficients of the GOE pairing in the raw Gaussians -/
noncomputable def D_cc (T : Mat n) (a b : Fin n) : ℝ :=
  if a < b then T a b + T b a else if a = b then Real.sqrt 2 * T a b else 0

lemma D_fr_symOfRaw (T : Mat n) (g : Fin n → Fin n → ℝ) :
    D_fr (symOfRaw n g) T = ∑ a, ∑ b, D_cc T a b * g a b := by
  unfold D_fr
  rw [D_sum_tri]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy a b with h | h | h
  · simp [D_cc, symOfRaw, h, h.ne, h.ne', not_lt.2 h.le]; ring
  · subst h; simp [D_cc, symOfRaw]; ring
  · simp [D_cc, h.ne', not_lt.2 h.le]

lemma D_sum_cc_sq (T : Mat n) :
    ∑ a, ∑ b, D_cc T a b ^ 2 = D_fr (T + T.transpose) (T + T.transpose) / 2 := by
  unfold D_fr
  rw [Finset.sum_div]
  simp_rw [Finset.sum_div]
  rw [D_sum_tri (fun a b => (T + T.transpose) a b * (T + T.transpose) a b / 2)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy a b with h | h | h
  · simp [D_cc, h]; ring
  · subst h; simp [D_cc]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  · simp [D_cc, h.ne', not_lt.2 h.le]

lemma D_charFun_gauss01 (c : ℝ) : ∫ x, cexp ((c * x : ℝ) * I) ∂(gaussianReal 0 1) = cexp (-(c ^ 2 : ℝ) / 2) := by
  have := charFun_gaussianReal (μ := 0) (v := 1) c
  rw [charFun_apply_real] at this
  push_cast at this ⊢
  rw [this]; congr 1; ring

lemma D_measurable_frexp (T : Mat n) : Measurable (fun M : Mat n => cexp ((D_fr M T : ℂ) * I)) := by
  apply Continuous.measurable; unfold D_fr; fun_prop

lemma D_goe_char (T : Mat n) :
    ∫ M, cexp ((D_fr M T : ℂ) * I) ∂(goe n) =
      cexp (-(D_fr (T + T.transpose) (T + T.transpose) : ℂ) / 4) := by
  unfold goe
  rw [integral_map (measurable_symOfRaw' n).aemeasurable (D_measurable_frexp T).aestronglyMeasurable]
  simp_rw [D_fr_symOfRaw, ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun a (ga : Fin n → ℝ) => ∏ b, cexp ((D_cc T a b * ga b : ℝ) * I))]
  have hin : ∀ a, ∫ ga : Fin n → ℝ, ∏ b, cexp ((D_cc T a b * ga b : ℝ) * I)
      ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) = ∏ b, cexp (-(D_cc T a b ^ 2 : ℝ) / 2) := by
    intro a
    rw [integral_fintype_prod_eq_prod (fun b (x : ℝ) => cexp ((D_cc T a b * x : ℝ) * I))]
    simp_rw [D_charFun_gauss01]
  simp_rw [hin, ← Complex.exp_sum]
  congr 1
  have hfr : (D_fr (T + T.transpose) (T + T.transpose) : ℂ) = 2 * ∑ a, ∑ b, ((D_cc T a b : ℂ)) ^ 2 := by
    have := D_sum_cc_sq T
    have h' : D_fr (T + T.transpose) (T + T.transpose) = 2 * ∑ a, ∑ b, D_cc T a b ^ 2 := by
      rw [this]; ring
    rw [h']; push_cast; ring
  rw [hfr, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast; ring

noncomputable def D_flat (M : Mat n) : EuclideanSpace ℝ (Fin n × Fin n) :=
  WithLp.toLp 2 (fun p => M p.1 p.2)

def D_unflat (t : EuclideanSpace ℝ (Fin n × Fin n)) : Mat n := fun a b => t (a, b)

lemma D_inner_flat (M : Mat n) (t : EuclideanSpace ℝ (Fin n × Fin n)) :
    inner ℝ (D_flat M) t = D_fr M (D_unflat t) := by
  simp [D_flat, D_unflat, D_fr, PiLp.inner_apply, Fintype.sum_prod_type, mul_comm]

lemma D_mat_ext (μ ν : Measure (Mat n)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ T : Mat n, ∫ M, cexp ((D_fr M T : ℂ) * I) ∂μ = ∫ M, cexp ((D_fr M T : ℂ) * I) ∂ν) :
    μ = ν := by
  have hf : Measurable (D_flat (n := n)) := by unfold D_flat; fun_prop
  have hu : Measurable (D_unflat (n := n)) := by unfold D_unflat; fun_prop
  have key : μ.map D_flat = ν.map D_flat := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply, charFun_apply, integral_map hf.aemeasurable (by fun_prop),
      integral_map hf.aemeasurable (by fun_prop)]
    simp_rw [D_inner_flat]
    exact h _
  have hid : D_unflat ∘ D_flat = (id : Mat n → Mat n) := funext fun M => rfl
  calc μ = (μ.map D_flat).map D_unflat := by rw [Measure.map_map hu hf, hid, Measure.map_id]
    _ = (ν.map D_flat).map D_unflat := by rw [key]
    _ = ν := by rw [Measure.map_map hu hf, hid, Measure.map_id]

end DGOE

section DGOE2
open Complex

lemma D_fr_eq_trace (X Y : Mat n) : D_fr X Y = (X.transpose * Y).trace := by
  simp only [D_fr, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

lemma D_orth_mul_transpose {U : Mat n} (hU : IsOrth U) : U * U.transpose = 1 :=
  mul_eq_one_comm.mp hU

lemma D_fr_conj (U M T : Mat n) : D_fr (U * M * U.transpose) T = D_fr M (U.transpose * T * U) := by
  rw [D_fr_eq_trace, D_fr_eq_trace]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [show U * (M.transpose * U.transpose) * T = U * (M.transpose * U.transpose * T) by
    simp [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp [Matrix.mul_assoc]

lemma D_fr_conj_self (U A : Mat n) (hU : IsOrth U) :
    D_fr (U.transpose * A * U) (U.transpose * A * U) = D_fr A A := by
  rw [D_fr_eq_trace, D_fr_eq_trace]
  have h1 := D_orth_mul_transpose hU
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  have : U.transpose * (A.transpose * U) * (U.transpose * A * U) =
      U.transpose * (A.transpose * A * U) := by
    calc U.transpose * (A.transpose * U) * (U.transpose * A * U)
        = U.transpose * A.transpose * (U * U.transpose) * A * U := by simp [Matrix.mul_assoc]
      _ = U.transpose * (A.transpose * A * U) := by rw [h1]; simp [Matrix.mul_assoc]
  rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, D_orth_mul_transpose hU, Matrix.mul_one]

lemma D_measurable_conj (U : Mat n) : Measurable (fun G : Mat n => U * G * U.transpose) := by
  apply Continuous.measurable
  exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

theorem goe_conj (U : Mat n) (hU : IsOrth U) :
    (goe n).map (fun G => U * G * U.transpose) = goe n := by
  have : IsFiniteMeasure ((goe n).map (fun G => U * G * U.transpose)) :=
    Measure.isFiniteMeasure_map _ _
  apply D_mat_ext
  intro T
  rw [integral_map (D_measurable_conj U).aemeasurable (D_measurable_frexp T).aestronglyMeasurable]
  simp_rw [D_fr_conj]
  rw [D_goe_char, D_goe_char]
  congr 3
  have : U.transpose * T * U + (U.transpose * T * U).transpose =
      U.transpose * (T + T.transpose) * U := by
    simp [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [this, D_fr_conj_self U _ hU]

end DGOE2

lemma D_trace_starProj (H : Submodule ℝ (Vec n)) :
    LinearMap.trace ℝ (Vec n) ((H.starProjection : Vec n →L[ℝ] Vec n) : Vec n →ₗ[ℝ] Vec n) =
      (Module.finrank ℝ H : ℝ) := by
  have hP : LinearMap.IsProj H ((H.starProjection : Vec n →L[ℝ] Vec n) : Vec n →ₗ[ℝ] Vec n) :=
    ⟨fun x => H.starProjection_apply_mem x,
      fun x hx => Submodule.starProjection_eq_self_iff.mpr hx⟩
  exact hP.trace

lemma D_measurableSet_finrank (m : ℕ) :
    MeasurableSet {H : Submodule ℝ (Vec n) | Module.finrank ℝ H = m} := by
  have hc : Continuous (fun P : Vec n →L[ℝ] Vec n =>
      LinearMap.trace ℝ (Vec n) (P : Vec n →ₗ[ℝ] Vec n)) :=
    ((LinearMap.trace ℝ (Vec n)).comp
      (ContinuousLinearMap.coeLM ℝ : (Vec n →L[ℝ] Vec n) →ₗ[ℝ] _)).continuous_of_finiteDimensional
  have hf := hc.measurable.comp (D_measurable_starProj (n := n))
  have heq : {H : Submodule ℝ (Vec n) | Module.finrank ℝ H = m} =
      (fun H : Submodule ℝ (Vec n) => LinearMap.trace ℝ (Vec n)
        ((H.starProjection : Vec n →L[ℝ] Vec n) : Vec n →ₗ[ℝ] Vec n)) ⁻¹' {(m : ℝ)} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, D_trace_starProj]
    exact Nat.cast_inj.symm
  rw [heq]
  exact hf (measurableSet_singleton _)

lemma D_actSub_eq_mix (U : Mat n) (hU : IsOrth U) : actSub U = D_mixMapU (orthIso U hU) := by
  funext H
  rw [actSub_of_orth hU]
  unfold D_mixMapU
  try rfl

theorem goe_map_topHalf (hn : Even n) (hn4 : 4 ≤ n) : (goe n).map (topHalf n) = grassLaw n := by
  have hmT := measurable_topHalf n
  have : IsProbabilityMeasure ((goe n).map (topHalf n)) :=
    Measure.isProbabilityMeasure_map hmT.aemeasurable
  have hact : ∀ U : Mat n, Measurable (actSub U) := fun U =>
    measurable_actSub.comp (measurable_const.prodMk measurable_id)
  refine core_eq actSub measurable_actSub (fun U R hU hR s => actSub_mul hU hR s) _ _ ?_ ?_
    (H0 n (n / 2)) ?_ ?_
  · intro U hU
    rw [Measure.map_map (hact U) hmT]
    have : actSub U ∘ topHalf n = topHalf n ∘ (fun G => U * G * U.transpose) := by
      funext G; simp [topHalf_conj U G hU]
    rw [this, ← Measure.map_map hmT (D_measurable_conj U), goe_conj U hU]
  · intro U hU
    rw [D_actSub_eq_mix U hU, D_mix_grass_inv]
  · have h1 : ∀ᵐ H : Submodule ℝ (Vec n) ∂((goe n).map (topHalf n)), Module.finrank ℝ H = n / 2 :=
      (ae_map_iff hmT.aemeasurable (D_measurableSet_finrank (n / 2))).mpr
        (ae_finrank_topHalf (by omega))
    filter_upwards [h1] with H hH
    exact exists_orth_sub (n / 2) (Nat.div_le_self _ _) H hH
  · have h1 : ∀ᵐ H : Submodule ℝ (Vec n) ∂(grassLaw n), Module.finrank ℝ H = n / 2 :=
      D_ae_grass _ (D_measurableSet_finrank (n / 2)) fun H hH => hH
    filter_upwards [h1] with H hH
    exact exists_orth_sub (n / 2) (Nat.div_le_self _ _) H hH

/-! ### Exchangeability -/

lemma D_mvec_smul (U : Mat n) (a : ℝ) (v : Vec n) : mvec U (a • v) = a • mvec U v := by
  simp [mvec]

lemma D_mvec_add (U : Mat n) (v w : Vec n) : mvec U (v + w) = mvec U v + mvec U w := by
  simp [mvec]

lemma D_mvec_sub (U : Mat n) (v w : Vec n) : mvec U (v - w) = mvec U v - mvec U w := by
  simp [mvec]

lemma D_norm_mvec {U : Mat n} (hU : IsOrth U) (v : Vec n) : ‖mvec U v‖ = ‖v‖ := by
  have h := hU.inner_mvec v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  have h1 := norm_nonneg (mvec U v)
  have h2 := norm_nonneg v
  nlinarith [sq_nonneg (‖mvec U v‖ - ‖v‖), sq_nonneg (‖mvec U v‖ + ‖v‖)]

lemma D_direction_mvec {U : Mat n} (hU : IsOrth U) (y : Vec n) :
    direction (mvec U y) = mvec U (direction y) := by
  unfold direction
  rw [D_mvec_smul, D_norm_mvec hU]

lemma D_Vdir_mvec {U : Mat n} (hU : IsOrth U) (x z : Vec n) :
    Vdir (mvec U x) (mvec U z) = mvec U (Vdir x z) := by
  unfold Vdir
  rw [hU.inner_mvec, ← D_mvec_smul, ← D_mvec_sub, D_direction_mvec hU]

lemma D_norm_direction {y : Vec n} (hy : y ≠ 0) : ‖direction y‖ = 1 := by
  unfold direction
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

/-- The random frame `(X, V)`. -/
noncomputable def D_frame (q : Vec n × Vec n) : Vec n × Vec n :=
  (direction q.1, Vdir (direction q.1) q.2)

lemma D_measurable_frame : Measurable (D_frame (n := n)) := by
  have h1 : Measurable (fun q : Vec n × Vec n => direction q.1) :=
    (measurable_direction (n := n)).comp measurable_fst
  have h2 : Measurable (fun q : Vec n × Vec n => Vdir (direction q.1) q.2) := by
    have h := (measurable_Vdir (n := n)).comp (h1.prodMk measurable_snd)
    simpa only [Function.comp_def] using h
  exact h1.prodMk h2

lemma D_frame_mvec {U : Mat n} (hU : IsOrth U) (q : Vec n × Vec n) :
    D_frame (mvec U q.1, mvec U q.2) = actFr U (D_frame q) := by
  simp only [D_frame, actFr, D_direction_mvec hU, D_Vdir_mvec hU]

lemma D_measurable_mvec' (U : Mat n) : Measurable (mvec U) :=
  (measurable_mvec (n := n)).of_uncurry_left

lemma D_gg_inv {U : Mat n} (hU : IsOrth U) :
    ((gaussVec n).prod (gaussVec n)).map (fun q => (mvec U q.1, mvec U q.2)) =
      (gaussVec n).prod (gaussVec n) := by
  have h := Measure.map_prod_map (gaussVec n) (gaussVec n) (D_measurable_mvec' U)
    (D_measurable_mvec' U)
  rw [gaussVec_map_mvec hU] at h
  exact h.symm

/-- Orthonormal frames. -/
def D_E : Set (Vec n × Vec n) := {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ inner ℝ p.1 p.2 = 0}

lemma D_measurableSet_E : MeasurableSet (D_E (n := n)) := by
  unfold D_E
  refine (measurableSet_eq_fun measurable_fst.norm measurable_const).inter
    ((measurableSet_eq_fun measurable_snd.norm measurable_const).inter
      (measurableSet_eq_fun (measurable_fst.inner measurable_snd) measurable_const))

lemma D_frame_mem {x z : Vec n} (hx : x ≠ 0)
    (hz : z ∉ (Submodule.span ℝ {direction x} : Set (Vec n))) : D_frame (x, z) ∈ D_E := by
  set X := direction x with hX
  have hX1 : ‖X‖ = 1 := D_norm_direction hx
  have hXX : inner ℝ X X = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hX1]; norm_num
  have hW : z - inner ℝ X z • X ≠ 0 := by
    intro h
    apply hz
    rw [sub_eq_zero] at h
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  refine ⟨hX1, D_norm_direction hW, ?_⟩
  show inner ℝ X (Vdir X z) = 0
  unfold Vdir direction
  rw [inner_smul_right, inner_sub_right, inner_smul_right, hXX]
  ring

lemma D_ae_frame (hn : 2 ≤ n) : ∀ᵐ q ∂((gaussVec n).prod (gaussVec n)), D_frame q ∈ D_E := by
  have hs : MeasurableSet (D_frame ⁻¹' (D_E (n := n))) := D_measurable_frame D_measurableSet_E
  change ∀ᵐ q ∂((gaussVec n).prod (gaussVec n)), q ∈ D_frame ⁻¹' (D_E (n := n))
  rw [Measure.ae_prod_mem_iff_ae_ae_mem hs]
  have hbot : (⊥ : Submodule ℝ (Vec n)) ≠ ⊤ := by
    intro h
    have := congrArg (fun W : Submodule ℝ (Vec n) => Module.finrank ℝ W) h
    simp only [finrank_bot, finrank_top, D_finrank_vec] at this
    omega
  have hx0 : ∀ᵐ x ∂(gaussVec n), x ≠ 0 := by
    rw [ae_iff]
    have := D_gaussVec_submodule_eq_zero (n := n) ⊥ hbot
    simpa using this
  filter_upwards [hx0] with x hx
  have hspan : Submodule.span ℝ {direction x} ≠ (⊤ : Submodule ℝ (Vec n)) := by
    intro h
    have := congrArg (fun W : Submodule ℝ (Vec n) => Module.finrank ℝ W) h
    simp only [finrank_top, D_finrank_vec] at this
    have h1 := finrank_span_singleton (K := ℝ) (v := direction x)
      (by intro h0; have := D_norm_direction hx; rw [h0, norm_zero] at this; norm_num at this)
    omega
  have hz : ∀ᵐ z ∂(gaussVec n), z ∉ (Submodule.span ℝ {direction x} : Set (Vec n)) := by
    rw [ae_iff]
    simpa using D_gaussVec_submodule_eq_zero _ hspan
  filter_upwards [hz] with z hz
  exact D_frame_mem hx hz

/-- The reflection of a frame in its own plane. -/
noncomputable def D_F (t : ℝ) (p : Vec n × Vec n) : Vec n × Vec n :=
  (t • p.1 + Real.sqrt (1 - t ^ 2) • p.2, Real.sqrt (1 - t ^ 2) • p.1 - t • p.2)

lemma D_measurable_F (t : ℝ) : Measurable (D_F (n := n) t) := by
  unfold D_F; fun_prop

lemma D_F_mem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {p : Vec n × Vec n} (hp : p ∈ D_E) :
    D_F t p ∈ D_E := by
  obtain ⟨h1, h2, h3⟩ := hp
  set s := Real.sqrt (1 - t ^ 2)
  have hs : s * s = 1 - t ^ 2 := Real.mul_self_sqrt (by nlinarith)
  have e1 : inner ℝ p.1 p.1 = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have e2 : inner ℝ p.2 p.2 = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have e3 : inner ℝ p.2 p.1 = (0 : ℝ) := by rw [real_inner_comm, h3]
  have hnorm : ∀ a : Vec n, inner ℝ a a = (1 : ℝ) → ‖a‖ = 1 := by
    intro a ha
    rw [real_inner_self_eq_norm_sq] at ha
    have := norm_nonneg a
    nlinarith [sq_nonneg (‖a‖ - 1)]
  refine ⟨hnorm _ ?_, hnorm _ ?_, ?_⟩
  · simp only [D_F, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, e1, e2,
      e3, h3, RCLike.conj_to_real]
    nlinarith
  · simp only [D_F, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, e1, e2,
      e3, h3, RCLike.conj_to_real]
    nlinarith
  · simp only [D_F, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right, e1, e2,
      e3, h3, RCLike.conj_to_real]
    ring

lemma D_F_actFr (t : ℝ) (U : Mat n) (p : Vec n × Vec n) :
    actFr U (D_F t p) = D_F t (actFr U p) := by
  simp only [D_F, actFr, D_mvec_add, D_mvec_sub, D_mvec_smul]

/-- The pair of Gaussians. -/
noncomputable def D_gg (n : ℕ) : Measure (Vec n × Vec n) := (gaussVec n).prod (gaussVec n)

/-- The law of the random frame. -/
noncomputable def D_mu (n : ℕ) : Measure (Vec n × Vec n) := (D_gg n).map D_frame

instance D_mu_prob : IsProbabilityMeasure (D_mu n) := by
  unfold D_mu D_gg; exact Measure.isProbabilityMeasure_map D_measurable_frame.aemeasurable

lemma D_measurable_actFr' (U : Mat n) : Measurable (actFr U) :=
  (measurable_actFr (n := n)).of_uncurry_left

lemma D_mu_inv (U : Mat n) (hU : IsOrth U) : (D_mu n).map (actFr U) = D_mu n := by
  unfold D_mu
  rw [Measure.map_map (D_measurable_actFr' U) D_measurable_frame]
  have : actFr U ∘ D_frame = D_frame ∘ (fun q : Vec n × Vec n => (mvec U q.1, mvec U q.2)) := by
    funext q; simp [D_frame_mvec hU]
  have hm : Measurable (fun q : Vec n × Vec n => (mvec U q.1, mvec U q.2)) :=
    ((D_measurable_mvec' U).comp measurable_fst).prodMk ((D_measurable_mvec' U).comp measurable_snd)
  rw [this, ← Measure.map_map D_measurable_frame hm]
  unfold D_gg
  rw [D_gg_inv hU]

lemma D_mu_E (hn : 2 ≤ n) : ∀ᵐ p ∂(D_mu n), p ∈ D_E :=
  (ae_map_iff D_measurable_frame.aemeasurable D_measurableSet_E).mpr (D_ae_frame hn)

lemma D_mu_F (hn : 2 ≤ n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    D_mu n = (D_mu n).map (D_F t) := by
  have hF := D_measurable_F (n := n) t
  have hνp : IsProbabilityMeasure ((D_mu n).map (D_F t)) :=
    Measure.isProbabilityMeasure_map hF.aemeasurable
  refine core_eq actFr measurable_actFr (fun U R _ _ p => actFr_mul U R p) _ _ D_mu_inv ?_
    (ee n 0, ee n 1) ?_ ?_
  · intro U hU
    rw [Measure.map_map (D_measurable_actFr' U) hF]
    have : actFr U ∘ D_F t = D_F t ∘ actFr U := by funext p; exact D_F_actFr t U p
    rw [this, ← Measure.map_map hF (D_measurable_actFr' U), D_mu_inv U hU]
  · filter_upwards [D_mu_E hn] with p hp
    obtain ⟨R, hR, h⟩ := exists_orth_frame hn p.1 p.2 hp.1 hp.2.1 hp.2.2
    exact ⟨R, hR, h⟩
  · have : ∀ᵐ p ∂((D_mu n).map (D_F t)), p ∈ D_E := by
      refine (ae_map_iff hF.aemeasurable D_measurableSet_E).mpr ?_
      filter_upwards [D_mu_E hn] with p hp
      exact D_F_mem ht0 ht1 hp
    filter_upwards [this] with p hp
    obtain ⟨R, hR, h⟩ := exists_orth_frame hn p.1 p.2 hp.1 hp.2.1 hp.2.2
    exact ⟨R, hR, h⟩

/-- `(a, b) ↦ (a, t a + s b)`. -/
noncomputable def D_G (t : ℝ) (p : Vec n × Vec n) : Vec n × Vec n :=
  (p.1, t • p.1 + Real.sqrt (1 - t ^ 2) • p.2)

lemma D_measurable_G (t : ℝ) : Measurable (D_G (n := n) t) := by
  unfold D_G; fun_prop

lemma D_GF (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p : Vec n × Vec n) :
    D_G t (D_F t p) = (t • p.1 + Real.sqrt (1 - t ^ 2) • p.2, p.1) := by
  have hs : Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) = 1 - t ^ 2 :=
    Real.mul_self_sqrt (by nlinarith)
  simp only [D_G, D_F, Prod.mk.injEq, true_and]
  have : t • (t • p.1 + Real.sqrt (1 - t ^ 2) • p.2) +
      Real.sqrt (1 - t ^ 2) • (Real.sqrt (1 - t ^ 2) • p.1 - t • p.2) =
      (t * t + Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) • p.1 := by
    simp only [smul_add, smul_sub, smul_smul, add_smul]
    rw [mul_comm (Real.sqrt (1 - t ^ 2)) t]; abel
  rw [this, hs]
  have : t * t + (1 - t ^ 2) = 1 := by ring
  rw [this, one_smul]

theorem exch (hn : 2 ≤ n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((gaussVec n).prod (gaussVec n)).map
        (fun q => (direction q.1, smooth t (direction q.1) q.2)) =
      ((gaussVec n).prod (gaussVec n)).map
        (fun q => (smooth t (direction q.1) q.2, direction q.1)) := by
  have hG := D_measurable_G (n := n) t
  have hF := D_measurable_F (n := n) t
  have hL : ((gaussVec n).prod (gaussVec n)).map
      (fun q => (direction q.1, smooth t (direction q.1) q.2)) = (D_mu n).map (D_G t) := by
    unfold D_mu D_gg
    rw [Measure.map_map hG D_measurable_frame]
    rfl
  have hR : ((gaussVec n).prod (gaussVec n)).map
      (fun q => (smooth t (direction q.1) q.2, direction q.1)) =
      ((D_mu n).map (D_F t)).map (D_G t) := by
    unfold D_mu D_gg
    rw [Measure.map_map hG hF, Measure.map_map (hG.comp hF) D_measurable_frame]
    congr 1
    funext q
    simp only [Function.comp_apply, D_GF t ht0 ht1]
    rfl
  rw [hL, hR, ← D_mu_F hn t ht0 ht1]

end VSPSqrt.L35Aux

namespace VSPSqrt.L35Aux

open MeasureTheory ProbabilityTheory Complex
variable {n : ℕ}

section Fsec
variable {X : Type*} [MeasurableSpace X] {ρ : Measure X}

/-- all natural moments -/
def F_AM {E : Type*} [NormedAddCommGroup E] (ρ : Measure X) (f : X → E) : Prop :=
  ∀ p : ℕ, MemLp f p ρ

instance F_holder2 (p : ℕ) :
    ENNReal.HolderTriple ((2 * p : ℕ) : ENNReal) ((2 * p : ℕ) : ENNReal) (p : ENNReal) := by
  constructor
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have h2 : ((2 * p : ℕ) : ENNReal) = 2 * (p : ENNReal) := by push_cast; ring
    rw [h2, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← add_mul,
      ENNReal.inv_two_add_inv_two, one_mul]

lemma F_AM.integrable {E : Type*} [NormedAddCommGroup E] {f : X → E} (h : F_AM ρ f) :
    Integrable f ρ := by
  have := h 1
  rw [Nat.cast_one] at this
  exact memLp_one_iff_integrable.1 this

lemma F_AM.mul {𝕜 : Type*} [NormedRing 𝕜] {f g : X → 𝕜} (hf : F_AM ρ f) (hg : F_AM ρ g) :
    F_AM ρ (fun x => f x * g x) := by
  intro p
  exact (hg (2 * p)).mul' (hf (2 * p))

lemma F_AM.add {E : Type*} [NormedAddCommGroup E] {f g : X → E} (hf : F_AM ρ f)
    (hg : F_AM ρ g) : F_AM ρ (fun x => f x + g x) := fun p => (hf p).add (hg p)

lemma F_AM.const [IsFiniteMeasure ρ] {E : Type*} [NormedAddCommGroup E] (c : E) :
    F_AM ρ (fun _ : X => c) := fun _ => memLp_const c

lemma F_AM.const_mul [IsFiniteMeasure ρ] {𝕜 : Type*} [NormedRing 𝕜] {f : X → 𝕜} (c : 𝕜)
    (hf : F_AM ρ f) : F_AM ρ (fun x => c * f x) := (F_AM.const c).mul hf

lemma F_AM.sum {E : Type*} [NormedAddCommGroup E] [IsFiniteMeasure ρ] {ι : Type*}
    (s : Finset ι) {f : ι → X → E} (hf : ∀ i ∈ s, F_AM ρ (f i)) :
    F_AM ρ (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F_AM.const (ρ := ρ) (0 : E)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma F_AM.prod {𝕜 : Type*} [NormedCommRing 𝕜] [IsFiniteMeasure ρ] {ι : Type*}
    (s : Finset ι) {f : ι → X → 𝕜} (hf : ∀ i ∈ s, F_AM ρ (f i)) :
    F_AM ρ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F_AM.const (ρ := ρ) (1 : 𝕜)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma F_AM.pow {𝕜 : Type*} [NormedCommRing 𝕜] [IsFiniteMeasure ρ] {f : X → 𝕜}
    (hf : F_AM ρ f) (m : ℕ) : F_AM ρ (fun x => f x ^ m) := by
  have := F_AM.prod (Finset.range m) (f := fun _ => f) (fun _ _ => hf)
  simpa using this

lemma F_AM.ofReal {f : X → ℝ} (hf : F_AM ρ f) : F_AM ρ (fun x => (f x : ℂ)) :=
  fun p => (hf p).ofReal

lemma F_AM.comp {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {E : Type*}
    [NormedAddCommGroup E] {f : X → E} (hf : F_AM ρ f) {g : Y → X}
    (hg : MeasurePreserving g ν ρ) : F_AM ν (fun y => f (g y)) :=
  fun p => (hf p).comp_measurePreserving hg

lemma F_AM.eval [IsFiniteMeasure ρ] {ι : Type*} [Fintype ι] {x : ι → X → ℂ}
    (hx : ∀ i, F_AM ρ (x i)) (P : MvPolynomial ι ℂ) :
    F_AM ρ (fun ω => MvPolynomial.eval (fun i => x i ω) P) := by
  simp_rw [MvPolynomial.eval_eq']
  exact F_AM.sum _ fun s _ => F_AM.const_mul _ (F_AM.prod _ fun i _ => (hx i).pow _)

lemma F_poly_rep {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {ι J : Type*} [Fintype J] (xr : ι → X → ℝ) (hxr : ∀ i, F_AM ν (xr i)) (idx : J → ι) :
    ∃ P : MvPolynomial ι ℂ, ∀ u : ι → ℝ,
      ∫ ω, ∏ j, ((u (idx j) : ℂ) + I * (xr (idx j) ω : ℂ)) ∂ν =
        MvPolynomial.eval (fun i => (u i : ℂ)) P := by
  classical
  refine ⟨∑ S ∈ (Finset.univ : Finset J).powerset,
      MvPolynomial.C (∫ ω, ∏ j ∈ Finset.univ \ S, (I * (xr (idx j) ω : ℂ)) ∂ν) *
        ∏ j ∈ S, MvPolynomial.X (idx j), ?_⟩
  intro u
  simp_rw [Finset.prod_add]
  rw [integral_finsetSum]
  · simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [integral_const_mul]; ring
  · intro S _
    exact F_AM.integrable (F_AM.const_mul _
      (F_AM.prod _ fun j _ => (hxr (idx j)).ofReal.const_mul I))

end Fsec

lemma F_measurable_entry (n : ℕ) (i j : Fin n) : Measurable (fun G : Mat n => G i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

lemma F_AM_xv (n : ℕ) (a : Fin n) : F_AM (gaussVec n) (fun y : Vec n => y a) := by
  intro p
  have : IsGaussian (gaussVec n) := by unfold gaussVec; infer_instance
  exact IsGaussian.memLp_dual (gaussVec n) (EuclideanSpace.proj a) p (by simp)

lemma F_AM_xm (n : ℕ) (ij : Fin n × Fin n) : F_AM (goe n) (fun G : Mat n => G ij.1 ij.2) := by
  intro p
  unfold goe
  rw [memLp_map_measure_iff (F_measurable_entry n ij.1 ij.2).aestronglyMeasurable
    (measurable_symOfRaw' n).aemeasurable]
  have hc : ∀ a b : Fin n, MemLp (fun g : Fin n → Fin n → ℝ => g a b) p
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
    intro a b
    have h1 := measurePreserving_eval (fun _ : Fin n => Measure.pi fun _ : Fin n =>
      gaussianReal 0 1) a
    have h2 := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) b
    exact ((memLp_id_gaussianReal' p (by simp)).comp_measurePreserving h2).comp_measurePreserving h1
  change MemLp (fun g => symOfRaw n g ij.1 ij.2) p _
  simp only [symOfRaw]
  split_ifs
  · exact (hc _ _).const_mul _
  · exact hc _ _
  · exact hc _ _

lemma integrable_Fk (n k : ℕ) :
    Integrable (fun p : Vec n × Mat n => Fk k n p.1 p.2) (gaussPair n) := by
  have hP := fun i : Fin (2 * k) → Fin n =>
    F_poly_rep (ν := gaussVec n) (fun a (z : Vec n) => z a) (F_AM_xv n) i
  choose P hP using hP
  have hQ := fun idx : Fin k → Fin n × Fin n =>
    F_poly_rep (ν := goe n) (fun ij (G' : Mat n) => G' ij.1 ij.2) (F_AM_xm n) idx
  choose Q hQ using hQ
  have hfst : MeasurePreserving Prod.fst (gaussPair n) (gaussVec n) := by
    unfold gaussPair; exact measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd (gaussPair n) (goe n) := by
    unfold gaussPair; exact measurePreserving_snd
  have hyc : ∀ a : Fin n, F_AM (gaussPair n) (fun p : Vec n × Mat n => ((p.1 a : ℝ) : ℂ)) :=
    fun a => ((F_AM_xv n a).ofReal).comp hfst
  have hGc : ∀ ij : Fin n × Fin n,
      F_AM (gaussPair n) (fun p : Vec n × Mat n => ((p.2 ij.1 ij.2 : ℝ) : ℂ)) :=
    fun ij => ((F_AM_xm n ij).ofReal).comp hsnd
  have hrep : (fun p : Vec n × Mat n => Fk k n p.1 p.2) = fun p =>
      ∑ i : Fin (2 * k) → Fin n, MvPolynomial.eval (fun a => ((p.1 a : ℝ) : ℂ)) (P i) *
        ((((2 * k).factorial : ℕ) : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * k)),
          MvPolynomial.eval (fun ij => ((p.2 ij.1 ij.2 : ℝ) : ℂ)) (Q (pairIdx (i ∘ σ)))) := by
    funext p
    simp only [Fk, Jsym]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    · rw [← hP i (fun a => p.1 a)]; rfl
    · congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← hQ _ (fun ij => p.2 ij.1 ij.2)]; rfl
  rw [hrep]
  have : IsProbabilityMeasure (gaussPair n) := by unfold gaussPair; infer_instance
  refine F_AM.integrable (F_AM.sum _ fun i _ => ?_)
  refine (F_AM.eval hyc (P i)).mul (F_AM.const_mul _ (F_AM.sum _ fun σ _ => ?_))
  exact F_AM.eval hGc _

/-! ### Partitions -/

section FPart
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
/-- Monotonicity of rectangle partitions in the bit budget. -/
def F_RectPartition_mono {d d' : ℕ} (T : RectPartition X Y d) (h : d ≤ d') :
    RectPartition X Y d' :=
  { T with card_le := T.card_le.trans (Nat.pow_le_pow_right (by norm_num) h) }

/-- Build a rectangle partition from a family indexed by a finite type. -/
noncomputable def F_ofFintype {d : ℕ} (ι : Type) [Fintype ι] (hcard : Fintype.card ι ≤ 2 ^ d)
    (A : ι → Set X) (B : ι → Set Y) (hA : ∀ i, MeasurableSet (A i))
    (hB : ∀ i, MeasurableSet (B i)) (hu : ∀ x y, ∃! i, x ∈ A i ∧ y ∈ B i) :
    RectPartition X Y d where
  m := Fintype.card ι
  card_le := hcard
  A i := A ((Fintype.equivFin ι).symm i)
  B i := B ((Fintype.equivFin ι).symm i)
  measurableSet_A i := hA _
  measurableSet_B i := hB _
  existsUnique x y := by
    obtain ⟨i, hi, huniq⟩ := hu x y
    refine ⟨Fintype.equivFin ι i, by simpa using hi, fun j hj => ?_⟩
    have := huniq _ hj
    rw [← this]; simp

lemma F_exists_partition_cost (D : Protocol Unit X Y) (hD : D.IsMeasurable)
    (hout : D.OutputInTranscript) :
    ∃ T : RectPartition X Y D.cost, ∀ i, ∃ b : Bool, ∀ x ∈ T.A i, ∀ y ∈ T.B i,
      D.run () x y = b := by
  induction D with
  | outA out =>
    obtain ⟨b, hb⟩ := hout
    refine ⟨F_ofFintype Unit (by simp [Protocol.cost]) (fun _ => Set.univ) (fun _ => Set.univ)
      (fun _ => MeasurableSet.univ) (fun _ => MeasurableSet.univ)
      (fun x y => ⟨(), by simp, fun _ _ => rfl⟩), fun i => ⟨b, fun x _ y _ => hb () x⟩⟩
  | outB out =>
    obtain ⟨b, hb⟩ := hout
    refine ⟨F_ofFintype Unit (by simp [Protocol.cost]) (fun _ => Set.univ) (fun _ => Set.univ)
      (fun _ => MeasurableSet.univ) (fun _ => MeasurableSet.univ)
      (fun x y => ⟨(), by simp, fun _ _ => rfl⟩), fun i => ⟨b, fun x _ y _ => hb () y⟩⟩
  | coin s p₀ p₁ ih₀ ih₁ =>
    cases hs : s () with
    | false =>
      obtain ⟨T, hT⟩ := ih₀ hD.2.1 hout.1
      refine ⟨F_RectPartition_mono T (le_max_left _ _), fun i => ?_⟩
      obtain ⟨b, hb⟩ := hT i
      exact ⟨b, fun x hx y hy => by simp only [Protocol.run, hs]; exact hb x hx y hy⟩
    | true =>
      obtain ⟨T, hT⟩ := ih₁ hD.2.2 hout.2
      refine ⟨F_RectPartition_mono T (le_max_right _ _), fun i => ?_⟩
      obtain ⟨b, hb⟩ := hT i
      exact ⟨b, fun x hx y hy => by simp only [Protocol.run, hs]; exact hb x hx y hy⟩
  | alice m p₀ p₁ ih₀ ih₁ =>
    obtain ⟨T₀, hT₀⟩ := ih₀ hD.2.1 hout.1
    obtain ⟨T₁, hT₁⟩ := ih₁ hD.2.2 hout.2
    have hm : Measurable (Function.uncurry m) := hD.1
    have hS1 : MeasurableSet {x | m () x = true} :=
      (hm.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton true)
    have hS0 : MeasurableSet {x | m () x = false} :=
      (hm.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton false)
    have hcard : Fintype.card (Fin T₀.m ⊕ Fin T₁.m) ≤ 2 ^ (1 + max p₀.cost p₁.cost) := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      have h0 := T₀.card_le.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left p₀.cost p₁.cost))
      have h1 := T₁.card_le.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right p₀.cost p₁.cost))
      rw [pow_add]; omega
    refine ⟨F_ofFintype (Fin T₀.m ⊕ Fin T₁.m) hcard
      (Sum.elim (fun i => T₀.A i ∩ {x | m () x = false}) (fun i => T₁.A i ∩ {x | m () x = true}))
      (Sum.elim T₀.B T₁.B)
      (fun i => by
        cases i with
        | inl i => exact (T₀.measurableSet_A i).inter hS0
        | inr i => exact (T₁.measurableSet_A i).inter hS1)
      (fun i => by
        cases i with
        | inl i => exact T₀.measurableSet_B i
        | inr i => exact T₁.measurableSet_B i)
      (fun x y => ?_), fun i => ?_⟩
    · cases hx : m () x with
      | false =>
        obtain ⟨i, hi, hu⟩ := T₀.existsUnique x y
        refine ⟨Sum.inl i, ⟨⟨hi.1, hx⟩, hi.2⟩, fun j hj => ?_⟩
        cases j with
        | inl j => exact congrArg Sum.inl (hu j ⟨hj.1.1, hj.2⟩)
        | inr j => exact absurd (hj.1.2.symm.trans hx) (by simp)
      | true =>
        obtain ⟨i, hi, hu⟩ := T₁.existsUnique x y
        refine ⟨Sum.inr i, ⟨⟨hi.1, hx⟩, hi.2⟩, fun j hj => ?_⟩
        cases j with
        | inl j => exact absurd (hj.1.2.symm.trans hx) (by simp)
        | inr j => exact congrArg Sum.inr (hu j ⟨hj.1.1, hj.2⟩)
    · change Fin (Fintype.card (Fin T₀.m ⊕ Fin T₁.m)) at i
      generalize hk : (Fintype.equivFin (Fin T₀.m ⊕ Fin T₁.m)).symm i = k
      cases k with
      | inl k =>
        obtain ⟨b, hb⟩ := hT₀ k
        refine ⟨b, fun x hx y hy => ?_⟩
        simp only [F_ofFintype, hk, Sum.elim_inl] at hx hy
        have h2 : m () x = false := hx.2
        simp only [Protocol.run]
        rw [if_neg (by simp [h2])]
        exact hb x hx.1 y hy
      | inr k =>
        obtain ⟨b, hb⟩ := hT₁ k
        refine ⟨b, fun x hx y hy => ?_⟩
        simp only [F_ofFintype, hk, Sum.elim_inr] at hx hy
        simp only [Protocol.run]
        rw [if_pos (show m () x = true from hx.2)]
        exact hb x hx.1 y hy
  | bob m p₀ p₁ ih₀ ih₁ =>
    obtain ⟨T₀, hT₀⟩ := ih₀ hD.2.1 hout.1
    obtain ⟨T₁, hT₁⟩ := ih₁ hD.2.2 hout.2
    have hm : Measurable (Function.uncurry m) := hD.1
    have hS1 : MeasurableSet {y | m () y = true} :=
      (hm.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton true)
    have hS0 : MeasurableSet {y | m () y = false} :=
      (hm.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton false)
    have hcard : Fintype.card (Fin T₀.m ⊕ Fin T₁.m) ≤ 2 ^ (1 + max p₀.cost p₁.cost) := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      have h0 := T₀.card_le.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left p₀.cost p₁.cost))
      have h1 := T₁.card_le.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right p₀.cost p₁.cost))
      rw [pow_add]; omega
    refine ⟨F_ofFintype (Fin T₀.m ⊕ Fin T₁.m) hcard
      (Sum.elim T₀.A T₁.A)
      (Sum.elim (fun i => T₀.B i ∩ {y | m () y = false}) (fun i => T₁.B i ∩ {y | m () y = true}))
      (fun i => by
        cases i with
        | inl i => exact T₀.measurableSet_A i
        | inr i => exact T₁.measurableSet_A i)
      (fun i => by
        cases i with
        | inl i => exact (T₀.measurableSet_B i).inter hS0
        | inr i => exact (T₁.measurableSet_B i).inter hS1)
      (fun x y => ?_), fun i => ?_⟩
    · cases hy : m () y with
      | false =>
        obtain ⟨i, hi, hu⟩ := T₀.existsUnique x y
        refine ⟨Sum.inl i, ⟨hi.1, ⟨hi.2, hy⟩⟩, fun j hj => ?_⟩
        cases j with
        | inl j => exact congrArg Sum.inl (hu j ⟨hj.1, hj.2.1⟩)
        | inr j => exact absurd (hj.2.2.symm.trans hy) (by simp)
      | true =>
        obtain ⟨i, hi, hu⟩ := T₁.existsUnique x y
        refine ⟨Sum.inr i, ⟨hi.1, ⟨hi.2, hy⟩⟩, fun j hj => ?_⟩
        cases j with
        | inl j => exact absurd (hj.2.2.symm.trans hy) (by simp)
        | inr j => exact congrArg Sum.inr (hu j ⟨hj.1, hj.2.1⟩)
    · change Fin (Fintype.card (Fin T₀.m ⊕ Fin T₁.m)) at i
      generalize hk : (Fintype.equivFin (Fin T₀.m ⊕ Fin T₁.m)).symm i = k
      cases k with
      | inl k =>
        obtain ⟨b, hb⟩ := hT₀ k
        refine ⟨b, fun x hx y hy => ?_⟩
        simp only [F_ofFintype, hk, Sum.elim_inl] at hx hy
        have h2 : m () y = false := hy.2
        simp only [Protocol.run]
        rw [if_neg (by simp [h2])]
        exact hb x hx y hy.1
      | inr k =>
        obtain ⟨b, hb⟩ := hT₁ k
        refine ⟨b, fun x hx y hy => ?_⟩
        simp only [F_ofFintype, hk, Sum.elim_inr] at hx hy
        simp only [Protocol.run]
        rw [if_pos (show m () y = true from hy.2)]
        exact hb x hx y hy.1


end FPart

theorem partition_bound (k d : ℕ) (P : Protocol Unit (Sphere n) (Submodule ℝ (Vec n)))
    (hP : P.IsMeasurable) (hcost : P.cost ≤ d) (hout : P.OutputInTranscript)
    (a : Vec n → Sphere n) (ha : Measurable a) (b : Mat n → Submodule ℝ (Vec n))
    (hb : Measurable b) :
    ENNReal.ofReal ‖∫ p, (((if P.run () (a p.1) (b p.2) then (1 : ℝ) else -1 : ℝ)) : ℂ) *
      Fk k n p.1 p.2 ∂(gaussPair n)‖ ≤ partitionBound n k d := by
  classical
  obtain ⟨T0, hT0⟩ := F_exists_partition_cost P hP hout
  let T := F_RectPartition_mono T0 hcost
  have hT : ∀ i, ∃ bb : Bool, ∀ x ∈ T.A i, ∀ y ∈ T.B i, P.run () x y = bb := hT0
  choose bf hbf using hT
  let T' : RectPartition (Vec n) (Mat n) d :=
    { m := T.m
      card_le := T.card_le
      A := fun i => a ⁻¹' T.A i
      B := fun i => b ⁻¹' T.B i
      measurableSet_A := fun i => ha (T.measurableSet_A i)
      measurableSet_B := fun i => hb (T.measurableSet_B i)
      existsUnique := fun x y => T.existsUnique (a x) (b y) }
  let s : Fin T.m → ℂ := fun i => (((if bf i then (1 : ℝ) else -1 : ℝ)) : ℂ)
  have hcell : ∀ i, MeasurableSet (T'.A i ×ˢ T'.B i) := fun i =>
    (T'.measurableSet_A i).prod (T'.measurableSet_B i)
  have hpt : ∀ p : Vec n × Mat n,
      (((if P.run () (a p.1) (b p.2) then (1 : ℝ) else -1 : ℝ)) : ℂ) * Fk k n p.1 p.2 =
        ∑ i, (T'.A i ×ˢ T'.B i).indicator (fun q => s i * Fk k n q.1 q.2) p := by
    intro p
    obtain ⟨i, hi, hu⟩ := T'.existsUnique p.1 p.2
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem (show p ∈ T'.A i ×ˢ T'.B i from hi)]
      have := hbf i (a p.1) hi.1 (b p.2) hi.2
      simp only [s, this]
    · intro j _ hj
      rw [Set.indicator_of_notMem]
      intro hj'
      exact hj (hu j hj')
    · intro h; exact absurd (Finset.mem_univ i) h
  have hint := integrable_Fk n k
  have hEq : ∫ p, (((if P.run () (a p.1) (b p.2) then (1 : ℝ) else -1 : ℝ)) : ℂ) *
      Fk k n p.1 p.2 ∂(gaussPair n) = ∑ i, s i * cellIntegral k n T' i := by
    simp_rw [hpt]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_indicator (hcell i), integral_const_mul]
      rfl
    · intro i _
      exact (hint.const_mul (s i)).indicator (hcell i)
  rw [hEq]
  have hle : ‖∑ i, s i * cellIntegral k n T' i‖ ≤ condAbsMean k n T' := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    unfold condAbsMean
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_mul]
    have : ‖s i‖ = 1 := by
      simp only [s]; split_ifs <;> simp
    rw [this, one_mul]
  calc ENNReal.ofReal ‖∑ i, s i * cellIntegral k n T' i‖
      ≤ ENNReal.ofReal (condAbsMean k n T') := ENNReal.ofReal_le_ofReal hle
    _ ≤ partitionBound n k d := le_iSup (fun T : RectPartition (Vec n) (Mat n) d =>
        ENNReal.ofReal (condAbsMean k n T)) T'

end VSPSqrt.L35Aux

namespace VSPSqrt.L35Aux

open MeasureTheory ProbabilityTheory
variable {n : ℕ}

lemma M_rpow_half (n k : ℕ) : (n : ℝ) ^ ((k : ℝ) / 2) = Real.sqrt n ^ k := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1; ring

lemma M_pow_div_fact (k : ℕ) : (k : ℝ) ^ k / k.factorial ≤ Real.exp 1 ^ k := by
  have := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (Nat.cast_nonneg _) k
  rwa [← Real.exp_one_pow] at this

lemma M_final_arith (n k : ℕ) (hn : 1 ≤ n) (c a L Br : ℝ) (hL : 1 ≤ L) (hBr : 0 ≤ Br)
    (ha : (k.factorial : ℝ) * (n : ℝ) ^ ((k : ℝ) / 2) * (6 : ℝ) ^ (-(k : ℝ) / 2) ≤ a)
    (hext : |a * c * L| * (k.factorial : ℝ) / (k : ℝ) ^ k ≤ 2 ^ k * Br) :
    |c| ≤ (2 * Real.exp 1 * Real.sqrt 6) ^ k /
          ((k.factorial : ℝ) * (n : ℝ) ^ ((k : ℝ) / 2)) * Br := by
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnk : (0 : ℝ) < (n : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hn' _
  have h6 : (0 : ℝ) < (6 : ℝ) ^ (-(k : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have h6' : (6 : ℝ) ^ (-(k : ℝ) / 2) * Real.sqrt 6 ^ k = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num)]
    have : -(k : ℝ) / 2 + 1 / 2 * k = 0 := by ring
    rw [this, Real.rpow_zero]
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hkk : (0 : ℝ) < (k : ℝ) ^ k ∨ k = 0 := by
    rcases Nat.eq_zero_or_pos k with h | h
    · exact Or.inr h
    · exact Or.inl (by positivity)
  -- |c| * a ≤ 2^k Br k^k / k!
  have h1 : |c| * a ≤ 2 ^ k * Br * ((k : ℝ) ^ k / k.factorial) := by
    have hpos : (0 : ℝ) < (k : ℝ) ^ k := by
      rcases hkk with h | h
      · exact h
      · subst h; simp
    have : |a * c * L| = a * |c| * L := by
      rw [abs_mul, abs_mul, abs_of_pos ha0, abs_of_pos (by linarith : (0:ℝ) < L)]
    rw [this] at hext
    rw [mul_div_assoc] at hext
    have h2 : a * |c| * L * ((k.factorial : ℝ) / (k : ℝ) ^ k) ≤ 2 ^ k * Br := hext
    have h3 : |c| * a ≤ a * |c| * L := by
      have := mul_le_mul_of_nonneg_left hL (mul_nonneg ha0.le (abs_nonneg c))
      nlinarith
    calc |c| * a ≤ a * |c| * L := h3
      _ = a * |c| * L * ((k.factorial : ℝ) / (k : ℝ) ^ k) * ((k : ℝ) ^ k / k.factorial) := by
          field_simp
      _ ≤ 2 ^ k * Br * ((k : ℝ) ^ k / k.factorial) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
  have h4 : |c| * a ≤ 2 ^ k * Br * Real.exp 1 ^ k :=
    h1.trans (mul_le_mul_of_nonneg_left (M_pow_div_fact k) (by positivity))
  have h5 : |c| * ((k.factorial : ℝ) * (n : ℝ) ^ ((k : ℝ) / 2) * (6 : ℝ) ^ (-(k : ℝ) / 2)) ≤
      2 ^ k * Br * Real.exp 1 ^ k :=
    (mul_le_mul_of_nonneg_left ha (abs_nonneg c)).trans h4
  rw [mul_pow, mul_pow]
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hf hnk)]
  calc |c| * ((k.factorial : ℝ) * (n : ℝ) ^ ((k : ℝ) / 2))
      = |c| * ((k.factorial : ℝ) * (n : ℝ) ^ ((k : ℝ) / 2) * (6 : ℝ) ^ (-(k : ℝ) / 2)) *
          Real.sqrt 6 ^ k := by rw [mul_assoc _ _ (Real.sqrt 6 ^ k), mul_assoc _ ((6:ℝ) ^ _), h6']; ring
    _ ≤ 2 ^ k * Br * Real.exp 1 ^ k * Real.sqrt 6 ^ k :=
        mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = _ := by ring

end VSPSqrt.L35Aux

namespace VSPSqrt.L35Aux

open MeasureTheory ProbabilityTheory
variable {n : ℕ}

lemma M_measurableSet_sphere : MeasurableSet (Sphere n : Set (Vec n)) :=
  Metric.isClosed_sphere.measurableSet

/-- Retraction onto the sphere with fallback `x`. -/
@[irreducible] noncomputable def M_retr (x : Sphere n) (y : Vec n) : Sphere n := by
  classical exact if h : y ∈ Sphere n then ⟨y, h⟩ else x

lemma M_retr_of_mem (x : Sphere n) (y : Vec n) (h : y ∈ Sphere n) : M_retr x y = ⟨y, h⟩ := by
  unfold M_retr; rw [dif_pos h]

lemma M_retr_coe (x y : Sphere n) : M_retr x (y : Vec n) = y := by
  simp [M_retr]

lemma M_measurable_retr : Measurable (fun p : Sphere n × Vec n => M_retr p.1 p.2) := by
  classical
  set S : Set (Sphere n × Vec n) := {p | p.2 ∈ Sphere n} with hS
  have hs : MeasurableSet S := measurable_snd M_measurableSet_sphere
  have hf : Measurable (fun p : S => (⟨p.1.2, p.2⟩ : Sphere n)) :=
    (measurable_snd.comp measurable_subtype_coe).subtype_mk
  have hg : Measurable (fun p : ↥(Sᶜ) => (p.1.1 : Sphere n)) :=
    measurable_fst.comp measurable_subtype_coe
  have := Measurable.dite hf hg hs
  convert this using 1
  funext p
  by_cases h : p.2 ∈ Sphere n
  · have h' : p ∈ S := h
    simp only [dif_pos h']; rw [M_retr_of_mem _ _ h]
  · have h' : p ∉ S := h
    simp only [dif_neg h']; unfold M_retr; rw [dif_neg h]

/-- Direction of a Gaussian vector, retracted to the sphere. -/
noncomputable def M_dirS (x0 : Sphere n) (y : Vec n) : Sphere n := M_retr x0 (direction y)

lemma M_measurable_dirS (x0 : Sphere n) : Measurable (M_dirS x0) := by
  have h1 : Measurable (fun y : Vec n => (x0, direction y)) :=
    measurable_const.prodMk measurable_direction
  have h2 := (M_measurable_retr (n := n)).comp h1
  unfold M_dirS
  exact h2

lemma M_gauss_sub_zero (W : Submodule ℝ (Vec n)) (hW : W ≠ ⊤) :
    gaussVec n (W : Set (Vec n)) = 0 := by
  have hperp : Wᗮ ≠ ⊥ := by
    rwa [Ne, Submodule.orthogonal_eq_bot_iff]
  obtain ⟨v, hv, hv0⟩ := Submodule.ne_bot_iff _ |>.mp hperp
  set L : StrongDual ℝ (Vec n) := innerSL ℝ v
  have hsub : (W : Set (Vec n)) ⊆ L ⁻¹' {0} := by
    intro g hg
    simp only [Set.mem_preimage, Set.mem_singleton_iff, L, innerSL_apply_apply]
    exact (Submodule.mem_orthogonal' W v).mp hv g hg
  refine measure_mono_null hsub ?_
  have hmap : (gaussVec n).map L =
      gaussianReal ((gaussVec n)[L]) (Var[L; gaussVec n]).toNNReal := by
    unfold gaussVec; exact IsGaussian.map_eq_gaussianReal L
  have hvar : Var[L; gaussVec n] = ‖v‖ ^ 2 := by
    unfold gaussVec; rw [variance_dual_stdGaussian]; simp [L]
  rw [← Measure.map_apply L.measurable (measurableSet_singleton 0), hmap, hvar]
  have : (‖v‖ ^ 2 : ℝ).toNNReal ≠ 0 := by
    have : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    positivity
  have := nullSingletonClass_gaussianReal (μ := (gaussVec n)[L]) this
  exact measure_singleton 0

lemma M_ae_ne_zero (hn : 1 ≤ n) : ∀ᵐ y ∂(gaussVec n), y ≠ 0 := by
  have h : gaussVec n ((⊥ : Submodule ℝ (Vec n)) : Set (Vec n)) = 0 := by
    apply M_gauss_sub_zero
    intro h
    have : (ee n 0 : Vec n) ∈ (⊥ : Submodule ℝ (Vec n)) := by rw [h]; trivial
    simp [ee, show 0 < n by omega] at this
  rw [ae_iff]; simpa using h

lemma M_direction_mem (y : Vec n) (hy : y ≠ 0) : direction y ∈ Sphere n := by
  rw [mem_sphere_zero_iff_norm, direction, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

lemma M_dirS_eq (x0 : Sphere n) (y : Vec n) (hy : y ≠ 0) :
    (M_dirS x0 y : Vec n) = direction y := by
  rw [M_dirS, M_retr_of_mem _ _ (M_direction_mem y hy)]

lemma M_map_dirS (hn : 1 ≤ n) (x0 : Sphere n) : (gaussVec n).map (M_dirS x0) = sigmaU n := by
  ext s hs
  rw [Measure.map_apply (M_measurable_dirS x0) hs]
  have hemb : MeasurableEmbedding (Subtype.val : Sphere n → Vec n) :=
    MeasurableEmbedding.subtype_coe M_measurableSet_sphere
  unfold sigmaU sphereLaw
  rw [hemb.comap_apply]
  have hφ : Measurable (fun g : Vec n => ‖(⊤ : Submodule ℝ (Vec n)).starProjection g‖⁻¹ •
      (⊤ : Submodule ℝ (Vec n)).starProjection g) := by
    simp only [Submodule.starProjection_top]
    exact measurable_id.norm.inv.smul measurable_id
  rw [Measure.map_apply hφ (hemb.measurableSet_image' hs)]
  apply measure_congr
  filter_upwards [M_ae_ne_zero hn] with y hy
  simp only [Submodule.starProjection_top, ContinuousLinearMap.id_apply]
  change (M_dirS x0 y ∈ s) = (‖y‖⁻¹ • y ∈ Subtype.val '' s)
  have h1 : (‖y‖⁻¹ • y : Vec n) = direction y := rfl
  rw [h1]
  apply propext
  constructor
  · intro h; exact ⟨_, h, M_dirS_eq x0 y hy⟩
  · rintro ⟨z, hz, hze⟩
    have : M_dirS x0 y = z := Subtype.ext (by rw [M_dirS_eq x0 y hy, hze])
    rwa [this]

lemma M_law (hn : Even n) (hn4 : 4 ≤ n) (x0 : Sphere n) :
    (gaussPair n).map (fun p => (M_dirS x0 p.1, topHalf n p.2)) = mu0 n := by
  unfold gaussPair mu0
  rw [← M_map_dirS (by omega) x0, ← goe_map_topHalf hn hn4,
    Measure.map_prod_map _ _ (M_measurable_dirS x0) (measurable_topHalf n)]
  rfl

end VSPSqrt.L35Aux

namespace VSPSqrt.L35Aux

open MeasureTheory ProbabilityTheory
variable {n : ℕ}

lemma M_measurable_gegenbauer (k : ℕ) (lam : ℝ) : Continuous (fun t => gegenbauer k lam t) := by
  unfold gegenbauer; fun_prop

lemma M_measurable_starProj :
    Measurable (fun H : Submodule ℝ (Vec n) => H.starProjection) := comap_measurable _

lemma M_measurable_reflForm :
    Measurable (fun q : Vec n × Submodule ℝ (Vec n) => reflForm n q.2 q.1) := by
  have h : Continuous (fun p : (Vec n →L[ℝ] Vec n) × Vec n => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have h2 : Continuous (fun p : (Vec n →L[ℝ] Vec n) × Vec n => (2:ℝ) • p.1 p.2 - p.2) :=
    (h.const_smul (2:ℝ)).sub continuous_snd
  have hc : Continuous (fun p : (Vec n →L[ℝ] Vec n) × Vec n =>
      inner ℝ p.2 ((2:ℝ) • p.1 p.2 - p.2)) :=
    continuous_inner.comp (continuous_snd.prodMk h2)
  have hm : Measurable (fun q : Vec n × Submodule ℝ (Vec n) => (q.2.starProjection, q.1)) :=
    (M_measurable_starProj.comp measurable_snd).prodMk measurable_fst
  have heq : (fun q : Vec n × Submodule ℝ (Vec n) => reflForm n q.2 q.1) =
      (fun p : (Vec n →L[ℝ] Vec n) × Vec n => inner ℝ p.2 ((2:ℝ) • p.1 p.2 - p.2)) ∘
        (fun q : Vec n × Submodule ℝ (Vec n) => (q.2.starProjection, q.1)) := by
    funext q; rfl
  rw [heq]
  exact hc.measurable.comp hm

lemma M_measurable_Kk (j : ℕ) :
    Measurable (fun q : Vec n × Submodule ℝ (Vec n) => Kk n j q.1 q.2) := by
  unfold Kk
  split_ifs
  · exact measurable_const
  · exact measurable_const.mul ((M_measurable_gegenbauer j _).measurable.comp M_measurable_reflForm)

lemma M_abs_reflForm_le (H : Submodule ℝ (Vec n)) (x : Vec n) :
    |reflForm n H x| ≤ 3 * ‖x‖ ^ 2 := by
  unfold reflForm
  calc |inner ℝ x ((2 : ℝ) • H.starProjection x - x)| ≤ ‖x‖ * ‖(2 : ℝ) • H.starProjection x - x‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (2 * ‖x‖ + ‖x‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        calc ‖(2 : ℝ) • H.starProjection x - x‖ ≤ ‖(2 : ℝ) • H.starProjection x‖ + ‖x‖ :=
              norm_sub_le _ _
          _ ≤ 2 * ‖x‖ + ‖x‖ := by
              rw [norm_smul, Real.norm_two]
              have := Submodule.norm_starProjection_apply_le H x
              linarith
    _ = 3 * ‖x‖ ^ 2 := by ring

lemma M_Kk_bound (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Vec n) (H : Submodule ℝ (Vec n)),
    ‖x‖ ≤ 2 → |Kk n j x H| ≤ C := by
  obtain ⟨C0, hC0⟩ := (isCompact_Icc (a := (-12 : ℝ)) (b := 12)).exists_bound_of_continuousOn
    (M_measurable_gegenbauer j (lamN n)).continuousOn
  refine ⟨1 + |(lamN n + j) / lamN n| * |C0|, by positivity, fun x H hx => ?_⟩
  unfold Kk
  split_ifs
  · have : 0 ≤ |(lamN n + j) / lamN n| * |C0| := by positivity
    rw [abs_one]; linarith
  · rw [abs_mul]
    have hr : reflForm n H x ∈ Set.Icc (-12 : ℝ) 12 := by
      have h1 := M_abs_reflForm_le H x
      have h2 : ‖x‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg x]
      rw [Set.mem_Icc]; constructor <;> [linarith [neg_abs_le (reflForm n H x)];
        linarith [le_abs_self (reflForm n H x)]]
    have := hC0 _ hr
    rw [Real.norm_eq_abs] at this
    nlinarith [abs_nonneg ((lamN n + j) / lamN n), le_abs_self C0]

lemma M_ae_good (hn : 2 ≤ n) :
    ∀ᵐ q ∂((gaussVec n).prod (gaussVec n)),
      q.1 ≠ 0 ∧ q.2 - inner ℝ (direction q.1) q.2 • direction q.1 ≠ 0 := by
  have hmeas : MeasurableSet {q : Vec n × Vec n |
      q.1 ≠ 0 ∧ q.2 - inner ℝ (direction q.1) q.2 • direction q.1 ≠ 0} := by
    have h1 : Measurable (fun q : Vec n × Vec n =>
        q.2 - inner ℝ (direction q.1) q.2 • direction q.1) := by
      have := measurable_direction (n := n)
      fun_prop
    exact (measurable_fst (measurableSet_singleton 0).compl).inter
      (h1 (measurableSet_singleton 0).compl)
  have key := (Measure.ae_prod_mem_iff_ae_ae_mem (μ := gaussVec n) (ν := gaussVec n) hmeas).2
  refine key ?_
  filter_upwards [M_ae_ne_zero (by omega)] with y hy
  have hsub : {z : Vec n | ¬ (y ≠ 0 ∧ z - inner ℝ (direction y) z • direction y ≠ 0)} ⊆
      ((ℝ ∙ direction y : Submodule ℝ (Vec n)) : Set (Vec n)) := by
    intro z hz
    simp only [Set.mem_setOf_eq, not_and, not_not] at hz
    have := hz hy
    rw [sub_eq_zero] at this
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hne : (ℝ ∙ direction y : Submodule ℝ (Vec n)) ≠ ⊤ := by
    intro h
    have h1 := Submodule.finrank_mono (le_of_eq h.symm)
    rw [finrank_top, finrank_euclideanSpace_fin] at h1
    have h2 := finrank_span_le_card (R := ℝ) ({direction y} : Set (Vec n))
    simp at h2
    omega
  rw [ae_iff]
  exact measure_mono_null hsub (M_gauss_sub_zero _ hne)

end VSPSqrt.L35Aux

namespace VSPSqrt.L35Aux

open MeasureTheory ProbabilityTheory
variable {n : ℕ}

lemma M_inner_Vdir (x z : Vec n) (hx : ‖x‖ = 1) : inner ℝ x (Vdir x z) = 0 := by
  unfold Vdir direction
  rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx]
  ring

lemma M_norm_Vdir (x z : Vec n) (hw : z - inner ℝ x z • x ≠ 0) : ‖Vdir x z‖ = 1 := by
  have := M_direction_mem _ hw
  rwa [mem_sphere_zero_iff_norm] at this

lemma M_smooth_mem (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x z : Vec n) (hx : ‖x‖ = 1)
    (hw : z - inner ℝ x z • x ≠ 0) : smooth t x z ∈ Sphere n := by
  rw [mem_sphere_zero_iff_norm]
  have hs : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  have h2 : ‖smooth t x z‖ ^ 2 = 1 := by
    unfold smooth
    rw [@norm_add_sq_real, inner_smul_left, inner_smul_right, M_inner_Vdir x z hx, norm_smul,
      norm_smul, M_norm_Vdir x z hw, hx]
    simp only [Real.norm_eq_abs, abs_of_nonneg ht0, abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [hs]
  have h3 : 0 ≤ ‖smooth t x z‖ := norm_nonneg _
  nlinarith [h2, h3]

lemma M_integrable_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : Measurable f) (c : ℝ) (hc : ∀ x, |f x| ≤ c) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable c (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hc x)

lemma M_norm_direction_le (y : Vec n) : ‖direction y‖ ≤ 1 := by
  unfold direction
  rw [norm_smul, norm_inv, norm_norm]
  by_cases h : ‖y‖ = 0
  · simp [h]
  · rw [inv_mul_cancel₀ h]

lemma M_norm_smooth_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x z : Vec n) (hx : ‖x‖ ≤ 1) :
    ‖smooth t x z‖ ≤ 2 := by
  unfold smooth
  have hs : Real.sqrt (1 - t ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith
  calc ‖t • x + Real.sqrt (1 - t ^ 2) • Vdir x z‖ ≤ ‖t • x‖ + ‖Real.sqrt (1 - t ^ 2) • Vdir x z‖ :=
        norm_add_le _ _
    _ ≤ 1 + 1 := by
        apply add_le_add
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
          nlinarith [norm_nonneg x]
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          have := M_norm_direction_le (z - inner ℝ x z • x)
          unfold Vdir
          nlinarith [norm_nonneg (direction (z - inner ℝ x z • x)), Real.sqrt_nonneg (1 - t ^ 2)]
    _ = 2 := by norm_num

/-- The per-subspace smoothing identity. -/
lemma M_perH (hn : Even n) (hn4 : 4 ≤ n) (x0 : Sphere n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (j : ℕ) (H : Submodule ℝ (Vec n)) (hH : Module.finrank ℝ H = n / 2)
    (ψ : Sphere n → ℝ) (hψ : Measurable ψ) (hψb : ∀ x, |ψ x| ≤ 1) :
    ∫ x, (∫ z, ψ (M_retr x (smooth t x z)) ∂(gaussVec n)) * Kk n j x H ∂(sigmaU n) =
      gfun n (2 * j) t * ∫ x, ψ x * Kk n j x H ∂(sigmaU n) := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨p, hp, hΔ, hpe0⟩ := (lemma_3_2 n hn hn4).1 j H hH
  have hpe : ∀ x : Vec n, ‖x‖ = 1 → Kk n j x H = MvPolynomial.eval (fun i => x i) p := hpe0
  obtain ⟨CK, hCK0, hCK⟩ := M_Kk_bound (n := n) j
  have hKm : Measurable (fun x : Vec n => Kk n j x H) := by
    have h := (M_measurable_Kk (n := n) j).comp
      ((measurable_id.prodMk measurable_const) : Measurable (fun x : Vec n => (x, H)))
    simpa only [Function.comp_def, id] using h
  set γ := gaussVec n
  -- measurability of the inner integrand
  have hA : Measurable (fun q : Sphere n × Vec n => ψ (M_retr q.1 (smooth t q.1 q.2))) := by
    have h1 : Measurable (fun q : Sphere n × Vec n => ((q.1 : Vec n), q.2)) :=
      (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
    have h2 : Measurable (fun q : Sphere n × Vec n => smooth t (q.1 : Vec n) q.2) :=
      (measurable_smooth t).comp h1
    have h3 : Measurable (fun q : Sphere n × Vec n => (q.1, smooth t (q.1 : Vec n) q.2)) :=
      measurable_fst.prodMk h2
    have h4 := (M_measurable_retr (n := n)).comp h3
    exact hψ.comp h4
  have hAint : StronglyMeasurable (fun x : Sphere n => ∫ z, ψ (M_retr x (smooth t x z)) ∂γ) :=
    hA.stronglyMeasurable.integral_prod_right'
  -- Step 1: pass to the Gaussian
  have hdir := M_map_dirS (n := n) (by omega) x0
  have hF1 : Measurable (fun x : Sphere n =>
      (∫ z, ψ (M_retr x (smooth t x z)) ∂γ) * Kk n j x H) :=
    hAint.measurable.mul (hKm.comp measurable_subtype_coe)
  have hF2 : Measurable (fun x : Sphere n => ψ x * Kk n j x H) :=
    hψ.mul (hKm.comp measurable_subtype_coe)
  have e1 := integral_map (μ := gaussVec n) (M_measurable_dirS x0).aemeasurable hF1.aestronglyMeasurable
  have e2 := integral_map (μ := gaussVec n) (M_measurable_dirS x0).aemeasurable hF2.aestronglyMeasurable
  rw [hdir] at e1 e2
  rw [e1, e2]
  -- Step 2: as a product integral
  set Ψ : Vec n × Vec n → ℝ := fun ab => ψ (M_retr x0 ab.2) * Kk n j ab.1 H with hΨ
  have hΨm : Measurable Ψ :=
    (hψ.comp (M_measurable_retr.comp (measurable_const.prodMk measurable_snd))).mul
      (hKm.comp measurable_fst)
  have hΨb : ∀ ab : Vec n × Vec n, ‖ab.1‖ ≤ 2 → |Ψ ab| ≤ CK := by
    intro ab hab
    simp only [hΨ, abs_mul]
    have := hψb (M_retr x0 ab.2)
    have := hCK ab.1 H hab
    nlinarith [abs_nonneg (ψ (M_retr x0 ab.2)), abs_nonneg (Kk n j ab.1 H)]
  have hgood := M_ae_good (n := n) hn2
  have hL : ∫ y, (∫ z, ψ (M_retr (M_dirS x0 y) (smooth t (M_dirS x0 y) z)) ∂γ) *
        Kk n j (M_dirS x0 y) H ∂γ =
      ∫ q, Ψ (direction q.1, smooth t (direction q.1) q.2) ∂(γ.prod γ) := by
    have hG : Measurable (fun q : Vec n × Vec n =>
        ψ (M_retr (M_dirS x0 q.1) (smooth t (M_dirS x0 q.1) q.2)) * Kk n j (M_dirS x0 q.1) H) :=
      (hA.comp ((M_measurable_dirS x0).comp measurable_fst |>.prodMk measurable_snd)).mul
        (hKm.comp (measurable_subtype_coe.comp ((M_measurable_dirS x0).comp measurable_fst)))
    have hGint : Integrable (fun q : Vec n × Vec n =>
        ψ (M_retr (M_dirS x0 q.1) (smooth t (M_dirS x0 q.1) q.2)) * Kk n j (M_dirS x0 q.1) H)
        (γ.prod γ) := by
      refine M_integrable_bdd _ _ hG CK fun q => ?_
      rw [abs_mul]
      have h1 := hψb (M_retr (M_dirS x0 q.1) (smooth t (M_dirS x0 q.1) q.2))
      have h2 := hCK (M_dirS x0 q.1) H (by
        have := (M_dirS x0 q.1).2; rw [mem_sphere_zero_iff_norm] at this; linarith)
      nlinarith [abs_nonneg (Kk n j (M_dirS x0 q.1) H), abs_nonneg (ψ (M_retr (M_dirS x0 q.1)
        (smooth t (M_dirS x0 q.1) q.2)))]
    calc _ = ∫ y, ∫ z, ψ (M_retr (M_dirS x0 y) (smooth t (M_dirS x0 y) z)) *
            Kk n j (M_dirS x0 y) H ∂γ ∂γ := by
          congr 1; funext y; rw [integral_mul_const]
      _ = _ := (integral_prod _ hGint).symm
      _ = _ := by
          refine integral_congr_ae ?_
          filter_upwards [hgood] with q hq
          have hd : (M_dirS x0 q.1 : Vec n) = direction q.1 := M_dirS_eq x0 q.1 hq.1
          have hx1 : ‖direction q.1‖ = 1 := by
            have := M_direction_mem q.1 hq.1; rwa [mem_sphere_zero_iff_norm] at this
          have hsm := M_smooth_mem t ht0 ht1 (direction q.1) q.2 hx1 hq.2
          simp only [hΨ]
          rw [hd, M_retr_of_mem _ _ hsm, M_retr_of_mem _ _ hsm]
  rw [hL]
  -- exchangeability
  have hex := exch (n := n) hn2 t ht0 ht1
  have hmap1 : Measurable (fun q : Vec n × Vec n =>
      (direction q.1, smooth t (direction q.1) q.2)) := by
    have h1 : Measurable (fun q : Vec n × Vec n => (direction q.1, q.2)) :=
      (measurable_direction.comp measurable_fst).prodMk measurable_snd
    have h2 := (measurable_smooth (n := n) t).comp h1
    refine (measurable_direction.comp measurable_fst).prodMk ?_
    simpa only [Function.comp_def] using h2
  have hmap2 : Measurable (fun q : Vec n × Vec n =>
      (smooth t (direction q.1) q.2, direction q.1)) := by
    have h1 : Measurable (fun q : Vec n × Vec n => (direction q.1, q.2)) :=
      (measurable_direction.comp measurable_fst).prodMk measurable_snd
    have h2 := (measurable_smooth (n := n) t).comp h1
    refine Measurable.prodMk ?_ (measurable_direction.comp measurable_fst)
    simpa only [Function.comp_def] using h2
  have hE : ∫ q, Ψ (direction q.1, smooth t (direction q.1) q.2) ∂(γ.prod γ) =
      ∫ q, Ψ (smooth t (direction q.1) q.2, direction q.1) ∂(γ.prod γ) := by
    rw [← integral_map hmap1.aemeasurable hΨm.aestronglyMeasurable,
      ← integral_map hmap2.aemeasurable hΨm.aestronglyMeasurable, hex]
  rw [hE]
  -- replace Kk by the harmonic polynomial
  set ψ' : Vec n → ℝ := fun v => ψ (M_retr x0 v) with hψ'
  have hψ'm : Measurable ψ' :=
    hψ.comp (M_measurable_retr.comp (measurable_const.prodMk measurable_id))
  have hR : ∫ q, Ψ (smooth t (direction q.1) q.2, direction q.1) ∂(γ.prod γ) =
      ∫ q, ψ' (direction q.1) *
        MvPolynomial.eval (fun i => smooth t (direction q.1) q.2 i) p ∂(γ.prod γ) := by
    refine integral_congr_ae ?_
    filter_upwards [hgood] with q hq
    have hx1 : ‖direction q.1‖ = 1 := by
      have := M_direction_mem q.1 hq.1; rwa [mem_sphere_zero_iff_norm] at this
    have hsm := M_smooth_mem t ht0 ht1 (direction q.1) q.2 hx1 hq.2
    rw [mem_sphere_zero_iff_norm] at hsm
    simp only [hΨ, hψ']
    rw [hpe _ hsm]
  rw [hR, eigen_avg hn2 (2 * j) p hp hΔ ψ' hψ'm 1 (fun x => hψb _) t ht0 ht1]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [M_ae_ne_zero (n := n) (by omega)] with y hy
  have hd : (M_dirS x0 y : Vec n) = direction y := M_dirS_eq x0 y hy
  have hx1 : ‖direction y‖ = 1 := by
    have := M_direction_mem y hy; rwa [mem_sphere_zero_iff_norm] at this
  simp only [hψ']
  rw [hd, ← hpe _ hx1]
  congr 1

end VSPSqrt.L35Aux

namespace VSPSqrt.L35Aux

open MeasureTheory ProbabilityTheory
variable {n : ℕ}

theorem M_measurable_run {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (P : Protocol Ω X Y) (hP : P.IsMeasurable) :
    Measurable (fun p : Ω × X × Y => P.run p.1 p.2.1 p.2.2) := by
  induction P with
  | outA out =>
    exact (hP : Measurable (Function.uncurry out)).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  | outB out =>
    exact (hP : Measurable (Function.uncurry out)).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  | coin s p₀ p₁ ih₀ ih₁ =>
    have hs : MeasurableSet {p : Ω × X × Y | s p.1 = true} :=
      (hP.1.comp measurable_fst) (measurableSet_singleton true)
    exact Measurable.ite hs (ih₁ hP.2.2) (ih₀ hP.2.1)
  | alice m p₀ p₁ ih₀ ih₁ =>
    have hs : MeasurableSet {p : Ω × X × Y | m p.1 p.2.1 = true} :=
      (hP.1.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
        (measurableSet_singleton true)
    exact Measurable.ite hs (ih₁ hP.2.2) (ih₀ hP.2.1)
  | bob m p₀ p₁ ih₀ ih₁ =>
    have hs : MeasurableSet {p : Ω × X × Y | m p.1 p.2.2 = true} :=
      (hP.1.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
        (measurableSet_singleton true)
    exact Measurable.ite hs (ih₁ hP.2.2) (ih₀ hP.2.1)

/-- The `±1` output of the protocol. -/
noncomputable def M_psi0 (P : Protocol Unit (Sphere n) (Submodule ℝ (Vec n)))
    (q : Sphere n × Submodule ℝ (Vec n)) : ℝ :=
  if P.run () q.1 q.2 then 1 else -1

lemma M_measurable_psi0 (P : Protocol Unit (Sphere n) (Submodule ℝ (Vec n)))
    (hP : P.IsMeasurable) : Measurable (M_psi0 P) := by
  have h0 : Measurable (fun q : Sphere n × Submodule ℝ (Vec n) => ((), q.1, q.2)) :=
    measurable_const.prodMk (measurable_fst.prodMk measurable_snd)
  have h := (M_measurable_run P hP).comp h0
  have hs : MeasurableSet {q : Sphere n × Submodule ℝ (Vec n) | P.run () q.1 q.2 = true} :=
    h (measurableSet_singleton true)
  exact Measurable.ite hs measurable_const measurable_const

lemma M_abs_psi0 (P : Protocol Unit (Sphere n) (Submodule ℝ (Vec n)))
    (q : Sphere n × Submodule ℝ (Vec n)) : |M_psi0 P q| ≤ 1 := by
  unfold M_psi0; split_ifs <;> simp

/-- The smoothed protocol output. -/
noncomputable def M_Phi (P : Protocol Unit (Sphere n) (Submodule ℝ (Vec n))) (t : ℝ)
    (q : Sphere n × Submodule ℝ (Vec n)) : ℝ :=
  ∫ z, M_psi0 P (M_retr q.1 (smooth t q.1 z), q.2) ∂(gaussVec n)

lemma M_measurable_inner (P : Protocol Unit (Sphere n) (Submodule ℝ (Vec n)))
    (hP : P.IsMeasurable) (t : ℝ) :
    Measurable (fun r : (Sphere n × Submodule ℝ (Vec n)) × Vec n =>
      M_psi0 P (M_retr r.1.1 (smooth t r.1.1 r.2), r.1.2)) := by
  have h1 : Measurable (fun r : (Sphere n × Submodule ℝ (Vec n)) × Vec n =>
      ((r.1.1 : Vec n), r.2)) :=
    (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
  have h2 := (measurable_smooth (n := n) t).comp h1
  have h3 : Measurable (fun r : (Sphere n × Submodule ℝ (Vec n)) × Vec n =>
      (r.1.1, smooth t (r.1.1 : Vec n) r.2)) :=
    (measurable_fst.comp measurable_fst).prodMk h2
  have h4 := (M_measurable_retr (n := n)).comp h3
  have h5 : Measurable (fun r : (Sphere n × Submodule ℝ (Vec n)) × Vec n =>
      (M_retr r.1.1 (smooth t r.1.1 r.2), r.1.2)) :=
    h4.prodMk (measurable_snd.comp measurable_fst)
  exact (M_measurable_psi0 P hP).comp h5

lemma M_measurable_Phi (P : Protocol Unit (Sphere n) (Submodule ℝ (Vec n)))
    (hP : P.IsMeasurable) (t : ℝ) : Measurable (M_Phi P t) :=
  (M_measurable_inner P hP t).stronglyMeasurable.integral_prod_right'.measurable

lemma M_abs_Phi (P : Protocol Unit (Sphere n) (Submodule ℝ (Vec n))) (t : ℝ)
    (q : Sphere n × Submodule ℝ (Vec n)) : |M_Phi P t q| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := gaussVec n) (C := 1)
    (f := fun z => M_psi0 P (M_retr q.1 (smooth t q.1 z), q.2))
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact M_abs_psi0 P _)
  simpa [M_Phi] using h

lemma M_hmeasDT (x0 : Sphere n) :
    Measurable (fun p : Vec n × Mat n => (M_dirS x0 p.1, topHalf n p.2)) :=
  ((M_measurable_dirS x0).comp measurable_fst).prodMk ((measurable_topHalf n).comp measurable_snd)

lemma M_lawint (hn : Even n) (hn4 : 4 ≤ n) (x0 : Sphere n)
    (f : Sphere n × Submodule ℝ (Vec n) → ℝ) (hf : Measurable f) :
    ∫ q, f q ∂(mu0 n) = ∫ p, f (M_dirS x0 p.1, topHalf n p.2) ∂(gaussPair n) := by
  rw [← M_law hn hn4 x0, integral_map (M_hmeasDT x0).aemeasurable hf.aestronglyMeasurable]

lemma M_fub (hn : Even n) (hn4 : 4 ≤ n) (x0 : Sphere n)
    (f : Sphere n × Submodule ℝ (Vec n) → ℝ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ q, |f q| ≤ C) :
    ∫ q, f q ∂(mu0 n) = ∫ G, ∫ x, f (x, topHalf n G) ∂(sigmaU n) ∂(goe n) := by
  rw [M_lawint hn hn4 x0 f hf]
  have hint : Integrable (fun p : Vec n × Mat n => f (M_dirS x0 p.1, topHalf n p.2))
      ((gaussVec n).prod (goe n)) :=
    M_integrable_bdd _ _ (hf.comp (M_hmeasDT x0)) C (fun p => hC _)
  unfold gaussPair
  rw [integral_prod_symm _ hint]
  congr 1; funext G
  have hg : Measurable (fun x : Sphere n => f (x, topHalf n G)) :=
    hf.comp (measurable_id.prodMk measurable_const)
  have e := integral_map (μ := gaussVec n) (M_measurable_dirS x0).aemeasurable
    hg.aestronglyMeasurable
  rw [M_map_dirS (by omega) x0] at e
  rw [e]

lemma M_measurable_KkS (j : ℕ) :
    Measurable (fun q : Sphere n × Submodule ℝ (Vec n) => Kk n j q.1 q.2) := by
  have h0 : Measurable (fun q : Sphere n × Submodule ℝ (Vec n) => ((q.1 : Vec n), q.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have h := (M_measurable_Kk (n := n) j).comp h0
  simpa only [Function.comp_def] using h

lemma M_PhiK (hn : Even n) (hn4 : 4 ≤ n) (x0 : Sphere n)
    (P : Protocol Unit (Sphere n) (Submodule ℝ (Vec n))) (hP : P.IsMeasurable)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (j : ℕ) :
    ∫ q, M_Phi P t q * Kk n j q.1 q.2 ∂(mu0 n) =
      gfun n (2 * j) t * ∫ q, M_psi0 P q * Kk n j q.1 q.2 ∂(mu0 n) := by
  obtain ⟨CK, hCK0, hCK⟩ := M_Kk_bound (n := n) j
  have hKb : ∀ q : Sphere n × Submodule ℝ (Vec n), |Kk n j q.1 q.2| ≤ CK := fun q =>
    hCK _ _ (by have := q.1.2; rw [mem_sphere_zero_iff_norm] at this; linarith)
  have hb1 : ∀ q, |M_Phi P t q * Kk n j q.1 q.2| ≤ CK := fun q => by
    rw [abs_mul]; have := M_abs_Phi P t q
    nlinarith [hKb q, abs_nonneg (M_Phi P t q), abs_nonneg (Kk n j q.1 q.2)]
  have hb2 : ∀ q, |M_psi0 P q * Kk n j q.1 q.2| ≤ CK := fun q => by
    rw [abs_mul]; have := M_abs_psi0 P q
    nlinarith [hKb q, abs_nonneg (M_psi0 P q), abs_nonneg (Kk n j q.1 q.2)]
  have hm1 : Measurable (fun q : Sphere n × Submodule ℝ (Vec n) => M_Phi P t q * Kk n j q.1 q.2) :=
    (M_measurable_Phi P hP t).mul (M_measurable_KkS j)
  have hm2 : Measurable (fun q : Sphere n × Submodule ℝ (Vec n) => M_psi0 P q * Kk n j q.1 q.2) :=
    (M_measurable_psi0 P hP).mul (M_measurable_KkS j)
  rw [M_fub hn hn4 x0 _ hm1 CK hb1, M_fub hn hn4 x0 _ hm2 CK hb2,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_finrank_topHalf (n := n) (by omega)] with G hG
  have hψ : Measurable (fun x : Sphere n => M_psi0 P (x, topHalf n G)) :=
    (M_measurable_psi0 P hP).comp (measurable_id.prodMk measurable_const)
  exact M_perH hn hn4 x0 t ht0 ht1 j (topHalf n G) hG _ hψ (fun x => M_abs_psi0 P _)

end VSPSqrt.L35Aux

namespace VSPSqrt.L35Aux

open MeasureTheory ProbabilityTheory
variable {n : ℕ}

lemma M_ae_pair_ne_zero (hn : 1 ≤ n) : ∀ᵐ p ∂(gaussPair n), p.1 ≠ 0 := by
  unfold gaussPair
  exact (Measure.quasiMeasurePreserving_fst).ae (M_ae_ne_zero hn)

lemma M_main_id (hn : Even n) (hn4 : 4 ≤ n) (k : ℕ) (x0 : Sphere n)
    (P : Protocol Unit (Sphere n) (Submodule ℝ (Vec n))) (hP : P.IsMeasurable)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (α : ℕ → ℝ)
    (hα : (gaussPair n)[fun p : Vec n × Mat n => Fk k n p.1 p.2 |
          MeasurableSpace.comap (fun p : Vec n × Mat n => (direction p.1, topHalf n p.2))
            inferInstance] =ᵐ[gaussPair n]
        (fun p => ((∑ j ∈ Finset.range (k + 1), α j * Kk n j (direction p.1) (topHalf n p.2) : ℝ) : ℂ))) :
    ∫ p, ((M_Phi P t (M_dirS x0 p.1, topHalf n p.2) : ℝ) : ℂ) * Fk k n p.1 p.2 ∂(gaussPair n) =
      ((∑ j ∈ Finset.range (k + 1),
        α j * (gfun n (2 * j) t * ∫ q, M_psi0 P q * Kk n j q.1 q.2 ∂(mu0 n)) : ℝ) : ℂ) := by
  have hDT : Measurable (fun p : Vec n × Mat n => (direction p.1, topHalf n p.2)) :=
    (measurable_direction.comp measurable_fst).prodMk ((measurable_topHalf n).comp measurable_snd)
  have hm := hDT.comap_le
  haveI : IsProbabilityMeasure (gaussPair n) := by unfold gaussPair; infer_instance
  set f : Vec n × Mat n → ℂ := fun p => ((M_Phi P t (M_dirS x0 p.1, topHalf n p.2) : ℝ) : ℂ)
    with hfdef
  have hg : Measurable (fun r : Vec n × Submodule ℝ (Vec n) =>
      ((M_Phi P t (M_retr x0 r.1, r.2) : ℝ) : ℂ)) := by
    have h1 : Measurable (fun r : Vec n × Submodule ℝ (Vec n) => (M_retr x0 r.1, r.2)) :=
      ((M_measurable_retr (n := n)).comp (measurable_const.prodMk measurable_fst)).prodMk
        measurable_snd
    exact Complex.measurable_ofReal.comp ((M_measurable_Phi P hP t).comp h1)
  have hfm : StronglyMeasurable[MeasurableSpace.comap
      (fun p : Vec n × Mat n => (direction p.1, topHalf n p.2)) inferInstance] f := by
    have h := @Measurable.comp _ _ _ (MeasurableSpace.comap
      (fun p : Vec n × Mat n => (direction p.1, topHalf n p.2)) inferInstance) _ _ _ _ hg
      (comap_measurable (fun p : Vec n × Mat n => (direction p.1, topHalf n p.2)))
    exact h.stronglyMeasurable
  have hFint : Integrable (fun p : Vec n × Mat n => Fk k n p.1 p.2) (gaussPair n) :=
    integrable_Fk n k
  have hfb : ∀ p, ‖f p‖ ≤ 1 := fun p => by
    simp only [hfdef, Complex.norm_real, Real.norm_eq_abs]; exact M_abs_Phi P t _
  have hfg : Integrable (fun p => f p * Fk k n p.1 p.2) (gaussPair n) :=
    hFint.bdd_mul (hfm.mono hm).aestronglyMeasurable (Filter.Eventually.of_forall hfb)
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
    hfm.aestronglyMeasurable hfg hFint
  simp only [ContinuousLinearMap.mul_apply'] at hpull
  -- real-valued pieces
  obtain ⟨CKs, hCKs⟩ : ∃ C : ℕ → ℝ, ∀ j, 0 ≤ C j ∧ ∀ (x : Vec n) (H : Submodule ℝ (Vec n)),
      ‖x‖ ≤ 2 → |Kk n j x H| ≤ C j := by
    choose C hC0 hC using fun j => M_Kk_bound (n := n) j
    exact ⟨C, fun j => ⟨hC0 j, hC j⟩⟩
  have hint_j : ∀ j, Integrable (fun p : Vec n × Mat n =>
      M_Phi P t (M_dirS x0 p.1, topHalf n p.2) * Kk n j (M_dirS x0 p.1 : Vec n) (topHalf n p.2))
      (gaussPair n) := by
    intro j
    refine M_integrable_bdd _ _ ?_ (CKs j) fun p => ?_
    · exact ((M_measurable_Phi P hP t).mul (M_measurable_KkS j)).comp (M_hmeasDT x0)
    · rw [abs_mul]
      have h1 := M_abs_Phi P t (M_dirS x0 p.1, topHalf n p.2)
      have h2 := (hCKs j).2 (M_dirS x0 p.1 : Vec n) (topHalf n p.2) (by
        have := (M_dirS x0 p.1).2; rw [mem_sphere_zero_iff_norm] at this; linarith)
      nlinarith [abs_nonneg (M_Phi P t (M_dirS x0 p.1, topHalf n p.2)),
        abs_nonneg (Kk n j (M_dirS x0 p.1 : Vec n) (topHalf n p.2)), (hCKs j).1]
  calc ∫ p, f p * Fk k n p.1 p.2 ∂(gaussPair n)
      = ∫ p, ((gaussPair n)[fun p => f p * Fk k n p.1 p.2 | MeasurableSpace.comap
          (fun p : Vec n × Mat n => (direction p.1, topHalf n p.2)) inferInstance]) p
          ∂(gaussPair n) :=
        (integral_condExp hm).symm
    _ = ∫ p, f p * ((gaussPair n)[fun p : Vec n × Mat n => Fk k n p.1 p.2 |
          MeasurableSpace.comap (fun p : Vec n × Mat n => (direction p.1, topHalf n p.2))
            inferInstance]) p ∂(gaussPair n) := integral_congr_ae hpull
    _ = ∫ p, ((M_Phi P t (M_dirS x0 p.1, topHalf n p.2) *
          ∑ j ∈ Finset.range (k + 1), α j * Kk n j (direction p.1) (topHalf n p.2) : ℝ) : ℂ)
          ∂(gaussPair n) := by
        refine integral_congr_ae ?_
        filter_upwards [hα] with p hp
        rw [hp]; simp only [hfdef]; push_cast; ring
    _ = ((∫ p, M_Phi P t (M_dirS x0 p.1, topHalf n p.2) *
          ∑ j ∈ Finset.range (k + 1), α j * Kk n j (direction p.1) (topHalf n p.2)
          ∂(gaussPair n) : ℝ) : ℂ) := integral_complex_ofReal
    _ = _ := by
        congr 1
        calc _ = ∫ p, ∑ j ∈ Finset.range (k + 1), α j *
              (M_Phi P t (M_dirS x0 p.1, topHalf n p.2) *
                Kk n j (M_dirS x0 p.1 : Vec n) (topHalf n p.2)) ∂(gaussPair n) := by
              refine integral_congr_ae ?_
              filter_upwards [M_ae_pair_ne_zero (n := n) (by omega)] with p hp
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [M_dirS_eq x0 p.1 hp]; ring
          _ = ∑ j ∈ Finset.range (k + 1), α j * ∫ p,
              M_Phi P t (M_dirS x0 p.1, topHalf n p.2) *
                Kk n j (M_dirS x0 p.1 : Vec n) (topHalf n p.2) ∂(gaussPair n) := by
              rw [integral_finset_sum _ (fun j _ => (hint_j j).const_mul (α j))]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [integral_const_mul]
          _ = _ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              congr 1
              rw [← M_PhiK hn hn4 x0 P hP t ht0 ht1 j]
              exact (M_lawint hn hn4 x0 _
                ((M_measurable_Phi P hP t).mul (M_measurable_KkS j))).symm

end VSPSqrt.L35Aux

namespace VSPSqrt.L35Aux

open MeasureTheory ProbabilityTheory
variable {n : ℕ}

lemma M_Pbound (k d : ℕ) (x0 : Sphere n)
    (P : Protocol Unit (Sphere n) (Submodule ℝ (Vec n))) (hP : P.IsMeasurable)
    (hcost : P.cost ≤ d) (hout : P.OutputInTranscript) (t : ℝ)
    (hB : partitionBound n k d ≠ ⊤) :
    ‖∫ p, ((M_Phi P t (M_dirS x0 p.1, topHalf n p.2) : ℝ) : ℂ) * Fk k n p.1 p.2 ∂(gaussPair n)‖
      ≤ (partitionBound n k d).toReal := by
  haveI : IsProbabilityMeasure (gaussPair n) := by unfold gaussPair; infer_instance
  have hin := M_measurable_inner P hP t
  -- the joint integrand
  set F : Vec n × (Vec n × Mat n) → ℂ := fun r =>
    ((M_psi0 P (M_retr (M_dirS x0 r.2.1) (smooth t (M_dirS x0 r.2.1) r.1), topHalf n r.2.2) : ℝ) : ℂ)
      * Fk k n r.2.1 r.2.2 with hFdef
  have hmeas0 : Measurable (fun r : Vec n × (Vec n × Mat n) =>
      M_psi0 P (M_retr (M_dirS x0 r.2.1) (smooth t (M_dirS x0 r.2.1) r.1), topHalf n r.2.2)) := by
    have h1 : Measurable (fun r : Vec n × (Vec n × Mat n) =>
        ((M_dirS x0 r.2.1, topHalf n r.2.2), r.1)) :=
      ((M_hmeasDT x0).comp measurable_snd).prodMk measurable_fst
    exact hin.comp h1
  have hFint : Integrable F ((gaussVec n).prod (gaussPair n)) := by
    have hF0 : Integrable (fun r : Vec n × (Vec n × Mat n) => Fk k n r.2.1 r.2.2)
        ((gaussVec n).prod (gaussPair n)) := (integrable_Fk n k).comp_snd (gaussVec n)
    refine hF0.bdd_mul (c := 1) (Complex.measurable_ofReal.comp hmeas0).aestronglyMeasurable
      (Filter.Eventually.of_forall fun r => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]; exact M_abs_psi0 P _
  have hswap := integral_integral_swap (f := fun z p => F (z, p)) hFint
  have hEq : ∫ p, ((M_Phi P t (M_dirS x0 p.1, topHalf n p.2) : ℝ) : ℂ) * Fk k n p.1 p.2
      ∂(gaussPair n) = ∫ z, ∫ p, F (z, p) ∂(gaussPair n) ∂(gaussVec n) := by
    rw [hswap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [hFdef]
    rw [integral_mul_const, integral_complex_ofReal]
    rfl
  rw [hEq]
  have hbd : ∀ z, ‖∫ p, F (z, p) ∂(gaussPair n)‖ ≤ (partitionBound n k d).toReal := by
    intro z
    have ha : Measurable (fun y : Vec n =>
        M_retr (M_dirS x0 y) (smooth t (M_dirS x0 y) z)) := by
      have h1 : Measurable (fun y : Vec n => ((M_dirS x0 y : Vec n), z)) :=
        (measurable_subtype_coe.comp (M_measurable_dirS x0)).prodMk measurable_const
      have h2 := (measurable_smooth (n := n) t).comp h1
      have h3 : Measurable (fun y : Vec n => (M_dirS x0 y, smooth t (M_dirS x0 y : Vec n) z)) :=
        (M_measurable_dirS x0).prodMk h2
      exact (M_measurable_retr (n := n)).comp h3
    have h := partition_bound k d P hP hcost hout _ ha (topHalf n) (measurable_topHalf n)
    rw [ENNReal.ofReal_le_iff_le_toReal hB] at h
    exact h
  have := norm_integral_le_of_norm_le_const (μ := gaussVec n)
    (Filter.Eventually.of_forall hbd)
  simpa using this

lemma M_gfun_eq (j : ℕ) (t : ℝ) :
    gfun n (2 * j) t = ∑ i ∈ Finset.range (j + 1),
      kap n (2 * j) i * (t ^ 2) ^ (j - i) * (1 - t ^ 2) ^ i := by
  unfold gfun
  have : 2 * j / 2 = j := by omega
  rw [this]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← pow_mul]
  have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have : 2 * j - 2 * i = 2 * (j - i) := by omega
  rw [this]

lemma M_L_ge (hn : 2 ≤ n) (k : ℕ) :
    1 ≤ ∑ i ∈ Finset.range (k + 1), kap n (2 * k) i * (-1) ^ i := by
  have hterm : ∀ i, kap n (2 * k) i * (-1) ^ i = ((2 * k).factorial : ℝ) /
      (((2 * k - 2 * i).factorial : ℝ) * 2 ^ i * (i.factorial : ℝ) * rhoMom n (2 * i)) := by
    intro i
    have h1 : ((-1 : ℝ) ^ i * (-1) ^ i) = 1 := by rw [← mul_pow]; norm_num
    unfold kap
    rw [div_mul_eq_mul_div, mul_comm ((-1 : ℝ) ^ i), mul_assoc, h1, mul_one]
  have hnn : ∀ i ∈ Finset.range (k + 1), 0 ≤ kap n (2 * k) i * (-1) ^ i := by
    intro i _
    rw [hterm]
    have := rhoMom_pos hn (2 * i)
    positivity
  have h0 := Finset.single_le_sum hnn (Finset.mem_range.2 (Nat.succ_pos k))
  have h00 : kap n (2 * k) 0 * (-1) ^ 0 = 1 := by
    rw [hterm]
    simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      rhoMom_zero]
    have : ((2 * k).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    field_simp
  linarith

end VSPSqrt.L35Aux

open MeasureTheory ProbabilityTheory Complex VSPSqrt VSPSqrt.L35Aux in
theorem solution (n k d : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (hk : 1 ≤ k)
    (P : Protocol Unit (Sphere n) (Submodule ℝ (Vec n)))
    (hP : P.IsMeasurable) (hcost : P.cost ≤ d) (hout : P.OutputInTranscript) :
    ENNReal.ofReal
        |∫ q, (if P.run () q.1 q.2 then (1 : ℝ) else -1) * Kk n k q.1 q.2 ∂(mu0 n)| ≤
      ENNReal.ofReal ((2 * Real.exp 1 * Real.sqrt 6) ^ k /
          ((k.factorial : ℝ) * (n : ℝ) ^ ((k : ℝ) / 2))) * partitionBound n k d := by
  obtain ⟨α, hα, hαk⟩ := lemma_3_4 n k hn hn4 hk
  have hpos : 0 < (2 * Real.exp 1 * Real.sqrt 6) ^ k /
      ((k.factorial : ℝ) * (n : ℝ) ^ ((k : ℝ) / 2)) := by
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
    have : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    positivity
  by_cases hB : partitionBound n k d = ⊤
  · rw [hB, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne']
    exact le_top
  set c : ℕ → ℝ := fun j => ∫ q, M_psi0 P q * Kk n j q.1 q.2 ∂(mu0 n) with hc
  have x0mem : (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)) ∈ Sphere n := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_single]; simp
  set x0 : Sphere n := ⟨_, x0mem⟩
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |∑ j ∈ Finset.range (k + 1), (fun j => α j * c j) j *
        ∑ i ∈ Finset.range (j + 1), (fun j i => kap n (2 * j) i) j i *
          (t ^ 2) ^ (j - i) * (1 - t ^ 2) ^ i| ≤ (partitionBound n k d).toReal := by
    intro t ht0 ht1
    have h1 := M_Pbound k d x0 P hP hcost hout t hB
    rw [M_main_id hn hn4 k x0 P hP t ht0 ht1 α hα, Complex.norm_real, Real.norm_eq_abs] at h1
    convert h1 using 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [M_gfun_eq]
    ring
  have hext := extract k hk (fun j => α j * c j) (fun j i => kap n (2 * j) i) _ key
  have hL := M_L_ge (n := n) (by omega) k
  have hfin := M_final_arith n k (by omega) (c k) (α k) _ (partitionBound n k d).toReal hL
    ENNReal.toReal_nonneg hαk hext
  rw [← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_mul hpos.le]
  exact ENNReal.ofReal_le_ofReal hfin
