-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NodeSep.embW_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:35:26.972807+00:00
-- url     : https://prove2.me/submissions/05042cde-eafc-495d-88c9-7a77fb426425

import Mathlib
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_f0.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatTw
import Definitions.hex_b0.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMap
import Definitions.hex_4c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemRangeOfKer
import Definitions.hex_ab.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmVecTranslate
import Theorems.hex_19.hex_77.Thm_GlobalTheory_CompanionTheory_NodeSep_locGL_unip
import Theorems.hex_29.hex_54.Thm_GlobalTheory_CompanionTheory_CTFin_IwaAd_map_unip
import Theorems.hex_be.hex_04.Thm_GlobalTheory_CuspRep_JointCont_map_unip
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_UnitarySplit_ga_ext
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_e5.hex_f5.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_unip_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open GlobalTheory.CompanionTheory.NodeSep PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NodeSep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}
namespace GlobalTheory.CompanionTheory.NodeSep
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) (u : BlockIx (r + s) r → w.adicCompletion E) :
    ∃ v : BlockIx (r + s) r → Ad E, embW (r + s) w (unip u) = unip v := by
  refine ⟨fun p => sFin E (sLoc E w (u p)), ?_⟩
  refine ga_ext ?_ ?_
  · rw [embW, MonoidHom.comp_apply, pInf_finGL, GlobalTheory.CompanionTheory.CTFin.IwaAd.map_unip]
    have : (fun p => pInf E (sFin E (sLoc E w (u p)))) = 0 := by
      funext p
      exact map_zero (infEq E).symm
    rw [this, unip_zero]
  · rw [embW, MonoidHom.comp_apply, pFin_finGL, GlobalTheory.CompanionTheory.CTFin.IwaAd.map_unip, locGL_unip]
    rfl
end GlobalTheory.CompanionTheory.NodeSep
