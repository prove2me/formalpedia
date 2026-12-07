-- Prove2me | solution 1 for PositivityTheory.ThKF0.Chr.axImp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:30:26.85279+00:00
-- url     : https://prove2.me/submissions/1c7a9b8f-720e-4b4e-922a-8852a01f3569

import Definitions.hex_78.hex_3f.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_ResAdm
import Definitions.hex_0a.hex_95.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsNeOfSurjOn
import Definitions.hex_79.hex_7c.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_RealTest
import Definitions.hex_9b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroMemSchA
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_60.hex_93.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_AdelicCoordinatesEvalZeroFormMemAdmissible
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
import Theorems.hex_b0.hex_b0.Thm_PositivityTheory_ThKF0_tw_bij
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Chr
variable {F : Type} [Field F] [NumberField F] {ψ : AddChar (AF F) ℂ}
namespace PositivityTheory.ThKF0.Chr
theorem _root_.solution (h : PositivityTheory.Mix.AdelSt) (hψ : IsStd ψ) : AxImp (adeleClass F) ψ := by
  intro κ _ S hS
  obtain ⟨e, e', he, -, -, h1, -⟩ := tw_bij h hψ
    (⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩ : Darboux (fun w w' : V (AF F) κ => w.1 ⬝ᵥ w'.2 - w'.1 ⬝ᵥ w.2) κ)
    ⟨S, fun w w' => (hS w w').symm⟩
  refine ⟨e, he.maps, he.adm, he.Heisenberg₂, fun φ hφ h0 => ?_⟩
  rw [← h1 φ hφ, h0, map_zero]
end PositivityTheory.ThKF0.Chr
