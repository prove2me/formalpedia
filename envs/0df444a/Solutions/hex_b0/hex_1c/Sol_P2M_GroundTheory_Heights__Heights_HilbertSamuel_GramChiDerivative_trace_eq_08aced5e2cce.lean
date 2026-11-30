-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_trace_eq_08aced5e2cce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:59:01.407336+00:00
-- url     : https://prove2.me/submissions/00d31198-74e6-4f60-9294-547701d68a58

import Mathlib
import Definitions.hex_f7.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGramChiDerivative
import Definitions.hex_88.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralOfBergman
import Definitions.hex_5d.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricChange
import Definitions.hex_76.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_HasDerivAtDet
import Definitions.hex_df.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGramChiDerivative
import Theorems.hex_17.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_integral_ptInner_sum_07cd54474ed1
import Theorems.hex_0f.hex_de.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_gram_posDef_c485006b5d7b
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_f1.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralOfBergman_iSup_ratio_eq_b7278e42daee
import Theorems.hex_7e.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralOfBergman_integral_ptInner_self_a661f0a447f4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology Metric ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M IntegralOfBergman
open scoped ComplexConjugate InnerProductSpace Matrix ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GramChiDerivative
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}
variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GramChiDerivative
theorem _root_.solution (W : Weight L) (dV : SmoothVolume A) {n : ℕ} {V : Submodule ℂ (Fin A.n → X → ℂ)}
    [FiniteDimensional ℂ V] (hV : V ≤ L.sections n)
    (e : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V) (f : X → ℂ) (hf : Continuous f) :
    ((gram W dV n (fun a ↦ (e a : Fin A.n → X → ℂ)))⁻¹ *
        Matrix.of (fun a a' ↦ ∫ x, f x * ptInner W n (e a : Fin A.n → X → ℂ) (e a') x ∂dV.μ)).trace =
      ∫ x, f x * (bergman W dV V n x : ℂ) ∂dV.μ := by
  have := dV.isProb
  have hdetG : IsUnit (gram W dV n (fun a ↦ (e a : Fin A.n → X → ℂ))).det :=
    (gram_posDef W dV hV e).det_pos.ne'.isUnit
  let ev : X → V →ₗ[ℂ] ℂ := fun x ↦
    { toFun := fun s ↦ (s : Fin A.n → X → ℂ) (chartIdx A x) x
      map_add' := fun s t ↦ by simp
      map_smul' := fun r s ↦ by simp }
  let c : InnerProductSpace.Core ℂ V := l2InnerCore W dV n V hV
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  let b := stdOrthonormalBasis ℂ V
  have hnorm : ∀ s : V, ‖s‖ ^ 2 = sectionL2NormSq W dV n s := fun s ↦ by
    rw [@norm_sq_eq_re_inner ℂ]
    change (∫ x, ptInner W n (s : Fin A.n → X → ℂ) s x ∂dV.μ).re = _
    rw [integral_ptInner_self, Complex.ofReal_re]
  have hpt : ∀ (s : V) (x : X), ptNormSq W n (s : Fin A.n → X → ℂ) x =
      ‖ev x s‖ ^ 2 * Real.exp (-(n : ℝ) * W.φ (chartIdx A x) x) := fun s x ↦ rfl
  have hB : ∀ x, bergman W dV V n x = ∑ a, ptNormSq W n (b a : Fin A.n → X → ℂ) x := by
    intro x
    rw [bergman]
    simp_rw [hpt, ← hnorm]
    rw [iSup_ratio_eq b (ev x) _ (Real.exp_pos _).le, Finset.sum_mul]
  have hsb : ∀ c, (b c : Fin A.n → X → ℂ) ∈ L.sections n := fun c ↦ hV (b c).2
  let P : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    Matrix.of fun a c ↦ ⟪b c, e a⟫_ℂ
  have hcoe : ∀ a, (e a : Fin A.n → X → ℂ) = ∑ c, P a c • (b c : Fin A.n → X → ℂ) := by
    intro a
    conv_lhs => rw [← b.sum_repr' (e a)]
    rw [Submodule.coe_sum]
    rfl
  have hmat : ∀ g : X → ℂ, Continuous g →
      Matrix.of (fun a a' ↦ ∫ x, g x * ptInner W n (e a : Fin A.n → X → ℂ) (e a') x ∂dV.μ) =
        P * Matrix.of (fun c d ↦ ∫ x, g x * ptInner W n (b c : Fin A.n → X → ℂ) (b d) x ∂dV.μ) *
          Pᴴ := by
    intro g hg
    ext a a'
    rw [Matrix.of_apply, hcoe a, hcoe a', integral_ptInner_sum W dV g hg _ _ _ hsb]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  have hgram : gram W dV n (fun a ↦ (e a : Fin A.n → X → ℂ)) = P * Pᴴ := by
    have h1 := hmat (fun _ ↦ 1) continuous_const
    have h2 : Matrix.of (fun c d ↦ ∫ x, (fun _ ↦ (1 : ℂ)) x *
        ptInner W n (b c : Fin A.n → X → ℂ) (b d) x ∂dV.μ) = 1 := by
      ext c d
      rw [Matrix.of_apply, Matrix.one_apply]
      simp only [one_mul]
      change ⟪b d, b c⟫_ℂ = _
      rw [orthonormal_iff_ite.1 b.orthonormal d c]
      exact if_congr eq_comm rfl rfl
    rw [h2, Matrix.mul_one] at h1
    rw [← h1]
    ext a a'
    simp [gram, ptInner]
  have hP : IsUnit P.det := by
    rw [hgram, Matrix.det_mul] at hdetG
    exact isUnit_of_mul_isUnit_left hdetG
  have hPh : IsUnit Pᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hP.star
  have hfun : ∀ x, f x * (bergman W dV V n x : ℂ) =
      ∑ c, f x * ptInner W n (b c : Fin A.n → X → ℂ) (b c) x := by
    intro x
    rw [hB x, ← Finset.mul_sum]
    congr 1
    push_cast
    exact Finset.sum_congr rfl fun c _ ↦ (ptInner_self W n _ x).symm
  rw [hmat f hf, hgram, Matrix.mul_inv_rev]
  set M := Matrix.of (fun c d ↦ ∫ x, f x * ptInner W n (b c : Fin A.n → X → ℂ) (b d) x ∂dV.μ)
    with hM
  have e1 : Pᴴ⁻¹ * P⁻¹ * (P * M * Pᴴ) = (Pᴴ⁻¹ * (P⁻¹ * P) * M) * Pᴴ := by
    simp only [Matrix.mul_assoc]
  rw [e1, Matrix.nonsing_inv_mul _ hP, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hPh, Matrix.one_mul]
  have hint : ∀ c, Integrable (fun x ↦ f x * ptInner W n (b c : Fin A.n → X → ℂ) (b c) x) dV.μ :=
    fun c ↦ (hf.mul (continuous_ptInner W (hsb c) (hsb c))).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  simp_rw [hfun]
  rw [integral_finsetSum _ fun c _ ↦ hint c, hM]
  rfl
end GroundTheory.Heights₂.Heights.HilbertSamuel.GramChiDerivative
