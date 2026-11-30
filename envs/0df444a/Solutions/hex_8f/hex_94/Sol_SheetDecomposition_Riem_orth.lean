-- Prove2me | solution 1 for SheetDecomposition.Riem.orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:49:50.021268+00:00
-- url     : https://prove2.me/submissions/a1c1a5c4-a550-4954-9c1d-617ce99d9f56

import Definitions.hex_c4.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsEigenComponentPolynomial
import Definitions.hex_f9.hex_e6.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifRiem
import Theorems.hex_c2.hex_2d.Thm_SheetDecomposition_Riem_adj_herm
import Theorems.hex_b2.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_EigCoef_extEmb_apply
import Theorems.hex_1a.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_EigCoef_mem_eigSp_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped TensorProduct
noncomputable section
open SheetDecomposition SheetDecomposition.Riem
open GlobalTheory.CompanionTheory.Ar.Cusp.EigCoef
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
namespace SheetDecomposition.Riem
theorem _root_.solution (R : RiemLat E g Λ) (s s' : 𝓞 E →+* ℂ) (hne : s ≠ s') (x : Fin g → ℂ) (hx : x ∈ eigSp R.B s)
    (y : Fin g → ℂ) (hy : y ∈ eigSp R.B s') : R.ip x y = 0 := by
  by_contra h0
  refine hne (RingHom.ext fun a => ?_)
  let a' : 𝓞 E := IsCMField.ringOfIntegersComplexConj E a
  have ha : (a' : E) = IsCMField.complexConj E (a : E) := rfl
  have e := adj_herm R a a' ha y x
  rw [mem_eigSp_iff.1 hy a, mem_eigSp_iff.1 hx a', star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul] at e
  have e2 : s a' = starRingEnd ℂ (s a) := by
    rw [← extEmb_apply s a', ← extEmb_apply s a]
    show extEmb s (a' : E) = starRingEnd ℂ (extEmb s (a : E))
    rw [ha, IsCMField.complexEmbedding_complexConj]
  have e3 : star (s a') = s a := by rw [e2]; exact Complex.conj_conj _
  rw [e3] at e
  exact (mul_right_cancel₀ h0 e).symm
end SheetDecomposition.Riem
