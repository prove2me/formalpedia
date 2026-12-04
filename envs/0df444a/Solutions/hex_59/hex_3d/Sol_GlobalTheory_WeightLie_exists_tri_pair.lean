-- Prove2me | solution 1 for GlobalTheory.WeightLie.exists_tri_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:04:14.466006+00:00
-- url     : https://prove2.me/submissions/0baace8d-16a7-43b9-8fa1-d22cace9cdad

import Mathlib
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_ad.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompOrd
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_52.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPfA
import Definitions.hex_c0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CabsDiagEqOne
import Definitions.hex_c3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameMulTriangularOrthonormal
import Definitions.hex_43.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NormWcharEqNormBchar
import Theorems.hex_73.hex_3d.Thm_GlobalTheory_WeightLie_moveMat_diag_ne
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_d0.hex_ab.Thm_GlobalTheory_FrameNormLie_Supp_mul
import Theorems.hex_6f.hex_43.Thm_GlobalTheory_FrameNormLie_Supp_mul_diag
import Theorems.hex_10.hex_73.Thm_GlobalTheory_FrameNormLie_im_diag_ortho
import Theorems.hex_ab.hex_a9.Thm_GlobalTheory_PerBor_det_of_support
import Theorems.hex_8e.hex_08.Thm_GlobalTheory_PerBor_inv_diag
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_PerBor_inv_support
import Theorems.hex_be.hex_a8.Thm_GlobalTheory_PerBor_moveMat_mulVec
import Theorems.hex_59.hex_12.Thm_GlobalTheory_UnitFrames_frame_mul_triangular_orthonormal
import Theorems.hex_4c.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_gram_lact
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Topology ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open scoped Matrix
open GlobalTheory GlobalTheory.WeightLie
open ReciprocityTheory.ChartRestriction.G GlobalTheory.FrameNormLie
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ}
namespace GlobalTheory.WeightLie
theorem _root_.solution {α : Type} [Fintype α] (X : Data E r) (idx : Fin g ≃ X.Ψ × Fin r) {t : Fin g → α}
    {w : Fin g → ℕ} (hinj : ∀ j j', t j = t j' → w j = w j' → j = j')
    (hs : ∀ b ∈ Bor X.Ψ r, Supp t w (PerBor.moveMat X.p0 idx b)) (x : Frame X.Ψ r) (hx : x ∈ X.dom)
    {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ) {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r) :
    ∃ T T' : Matrix (Fin g) (Fin g) ℂ, Supp t w T ∧ Supp t w T' ∧ (∀ j, T j j ≠ 0) ∧
      (∀ j, T' j j = T j j * (PerBor.moveMat X.p0 idx b j j)⁻¹) ∧
      (∀ v v', (hermForm (Matrix.diagonal (diagXi X idx)) (T *ᵥ perVec X idx x v) (T *ᵥ perVec X idx x v')).im =
        ((Algebra.trace ℚ E (-X.ξ0 * herm X.Gm v v') : ℚ) : ℝ)) ∧
      ∀ v v', (hermForm (Matrix.diagonal (diagXi X idx)) (T' *ᵥ perVec X idx (rmul (lact γ x) b) v)
        (T' *ᵥ perVec X idx (rmul (lact γ x) b) v')).im =
        ((Algebra.trace ℚ E (-X.ξ0 * herm X.Gm v v') : ℚ) : ℝ) := by
  obtain ⟨x₀, b₀, hb₀, hgr, rfl⟩ :=
    (UnitFrames.frame_mul_triangular_orthonormal E r X.p0 X.Ψ X.Gm X.Gm_herm).1 x hx
  have hd : IsUnit (PerBor.moveMat X.p0 idx b).det := by
    rw [PerBor.det_of_support t w hinj _ (hs b hb), isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun j _ => moveMat_diag_ne _ idx hb j
  have hm : ∀ b ∈ Bor X.Ψ r, ∀ y v, PerBor.moveMat X.p0 idx b *ᵥ perVec X idx y v = perVec X idx (rmul y b) v :=
    fun b hb y v => (PerBor.moveMat_mulVec X.p0 idx hb X.Gm y v (perVec X idx y v) (perVec X idx (rmul y b) v)
      (fun _ => rfl) (fun _ => rfl)).symm
  have hi : Supp t w (PerBor.moveMat X.p0 idx b)⁻¹ := PerBor.inv_support t w _ hd (hs b hb)
  have he : rmul (lact γ x) b₀ = lact γ (rmul x b₀) := funext fun τ =>
    Matrix.mul_assoc ((γ : Matrix (Fin r) (Fin r) E).map τ.1) (mat x τ) (mat b₀ τ)
  have h2 : ∀ v, (PerBor.moveMat X.p0 idx b₀ * (PerBor.moveMat X.p0 idx b)⁻¹) *ᵥ
      perVec X idx (rmul (lact γ x) b) v = perVec X idx (lact γ (rmul x b₀)) v := fun v => by
    rw [← hm b hb, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul_cancel_right _ _ hd, hm b₀ hb₀, he]
  refine ⟨PerBor.moveMat X.p0 idx b₀, PerBor.moveMat X.p0 idx b₀ * (PerBor.moveMat X.p0 idx b)⁻¹, hs b₀ hb₀,
    (hs b₀ hb₀).mul hi, moveMat_diag_ne _ idx hb₀, fun j => ?_, fun v v' => ?_, fun v v' => ?_⟩
  · rw [Supp.mul_diag hinj (hs b₀ hb₀) hi, PerBor.inv_diag t w hinj _ hd (hs b hb)]
  · rw [hm b₀ hb₀, hm b₀ hb₀, im_diag_ortho X idx _ hgr]
  · rw [h2, h2, im_diag_ortho X idx _ fun τ => (AR.Up.PairUnfoldPf.gram_lact X hγ _ τ).trans (hgr τ)]
end GlobalTheory.WeightLie
