-- Prove2me | solution 1 for CompanionTheory.Groth.GrothendieckCommutativity.jhMult_pair_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:46:49.766258+00:00
-- url     : https://prove2.me/submissions/24a36a6b-7691-459f-9cc4-70db934855ff

import Mathlib
import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarisableOfSquareIntegrable
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_b0.hex_e5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GelfandKazhdanContragredientImports
import Definitions.hex_9a.hex_ad.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LocalLanglandsOfIrreducibleAdmissibleImports
import Definitions.hex_44.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ProductTransposeInverseDualReverseImports
import Definitions.hex_b5.hex_65.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ContragredientProductIrreducibleImports
import Definitions.hex_63.hex_55.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DualClassInvolutiveImports
import Definitions.hex_72.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGLStatement
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_34.hex_e5.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_BernsteinZelevinsky_TopAdm
import Definitions.hex_92.hex_28.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ClassProductIrreducibleCast
import Theorems.hex_18.hex_0c.Thm_CompanionTheory_Groth_GrothendieckCommutativity_jhMult_le_comp
import Theorems.hex_33.hex_3f.Thm_CompanionTheory_Groth_GrothendieckCommutativity_jhMult_le_contra
import Theorems.hex_21.hex_d0.Thm_CompanionTheory_Groth_GrothendieckCommutativity_prodIrr_congr
import Theorems.hex_03.hex_cf.Thm_CompanionTheory_Tls2_BZGL_irreducibleAdmissibleGL_top
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_dd.hex_67.Thm_GlobalTheory_LocGL_isSmooth_prodIrr
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_14.hex_2e.Thm_GlobalTheory_SmGL_jhMult_congr_left
import Theorems.hex_37.hex_92.Thm_GlobalTheory_SqIntUnit_compactOpen_basis
import Theorems.hex_b2.hex_ed.Thm_GlobalTheory_T_contragredient_product_irreducible
import Theorems.hex_a6.hex_f9.Thm_GlobalTheory_T_dual_class_involutive
import Theorems.hex_03.hex_2e.Thm_GlobalTheory_T_gelfand_kazhdan_contragredient
import Theorems.hex_b7.hex_5a.Thm_GlobalTheory_T_local_langlands_of_irreducible_admissible
import Theorems.hex_5d.hex_d6.Thm_GlobalTheory_T_product_transpose_inverse_dual_reverse
import Theorems.hex_b4.hex_e6.Thm_GlobalTheory_ThetaLiftGL_compactOpen_basis
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
set_option synthInstance.maxHeartbeats 400000
open CompanionTheory CompanionTheory.Groth CompanionTheory.Groth.GrothendieckCommutativity
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option maxHeartbeats 1000000
namespace CompanionTheory.Groth.GrothendieckCommutativity
theorem _root_.solution (x y : IrrGL k) {N : ℕ} (h1 : ∑ a, (![x, y] a).1 = N) (h2 : ∑ a, (![y, x] a).1 = N)
    (σ : IrrRep (GL (Fin N) k)) : jhMult σ.ρ (prodIrr ![x, y] h1) ≤ jhMult σ.ρ (prodIrr ![y, x] h2) := by
  have hA := CompanionTheory.Tls2.BZGL.irreducibleAdmissibleGL_top
  have hGK : GKLocal k := GlobalTheory.T.local_langlands_of_irreducible_admissible hA
  obtain ⟨hd', ⟨E1⟩⟩ := GlobalTheory.T.product_transpose_inverse_dual_reverse hA hGK ![x, y] h1
  obtain ⟨hd'', ⟨E2⟩⟩ := GlobalTheory.T.contragredient_product_irreducible hA (fun a => dualCl (![x, y] (Fin.rev a))) hd'
  have hz : (fun a => dualCl (dualCl (![x, y] (Fin.rev a)))) = ![y, x] := by
    funext a
    fin_cases a
    · exact GlobalTheory.T.dual_class_involutive hA y
    · exact GlobalTheory.T.dual_class_involutive hA x
  obtain ⟨E3⟩ := prodIrr_congr hz hd'' h2
  obtain ⟨G1⟩ := GlobalTheory.T.gelfand_kazhdan_contragredient hGK N σ.ρ σ.smooth σ.irr
  have hG := GlobalTheory.SqIntUnit.compactOpen_basis k N
  have hσa : IsAdmissible σ.ρ := hA k N _ σ.ρ σ.smooth σ.irr
  calc jhMult σ.ρ (prodIrr ![x, y] h1)
      ≤ jhMult (σ.ρ.comp (thetaW k N)) ((prodIrr ![x, y] h1).comp (thetaW k N)) := jhMult_le_comp _ _ _
    _ = jhMult (contra σ.ρ) (prodIrr (fun a => dualCl (![x, y] (Fin.rev a))) hd') := by
        rw [jhMult_congr_left G1, jhMult_congr_right _ E1]
    _ ≤ jhMult (contra (contra σ.ρ)) (contra (prodIrr (fun a => dualCl (![x, y] (Fin.rev a))) hd')) :=
        jhMult_le_contra hG (isSmooth_prodIrr _ _) _
    _ = jhMult σ.ρ (prodIrr ![y, x] h2) := by
        rw [← jhMult_congr_left (GlobalTheory.ContraRefl.evEquiv hG hσa), jhMult_congr_right _ E2,
          jhMult_congr_right _ E3]
end CompanionTheory.Groth.GrothendieckCommutativity
