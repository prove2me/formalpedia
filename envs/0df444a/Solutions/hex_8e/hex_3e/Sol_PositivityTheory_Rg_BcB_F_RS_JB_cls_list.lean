-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.RS.JB.cls_list
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:42:00.323234+00:00
-- url     : https://prove2.me/submissions/a3f6ad2f-e1f1-4c54-97da-c0ffcce16a29

import Definitions.hex_fb.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_ParabolicInductionCongr
import Definitions.hex_8a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicProductEquivProductOfPartition
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_e1.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EquivContraLocComp
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_f3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwistDiscreteCsd
import Definitions.hex_97.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_OfEqOfLocComp
import Theorems.hex_fd.hex_52.Thm_PositivityTheory_Rg_BcB_F_RS_JB_join_parts
import Theorems.hex_53.hex_6d.Thm_PositivityTheory_Rg_BcB_F_RS_JB_cls_append
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c8.hex_10.Thm_PositivityTheory_Rg_BcB_F_RS_JB_Iso_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host
open GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.ProdReorder
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.RS.JB
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.F.RS.JB
theorem _root_.solution {n a b : ℕ} {χ₁ χ₂ : HChar E} {Pa : Pre E a} {Pb : Pre E b} {D : Pre E n} (w : HeightOneSpectrum (𝓞 E))
    (hJ : IsJoin χ₁ χ₂ Pa Pb D) :
    List.ofFn (fun i => D.cls i w) = List.ofFn (twCls χ₁ Pa w) ++ List.ofFn (twCls χ₂ Pb w) := by
  obtain ⟨hc, hD⟩ := join_parts hJ
  rw [← List.ofFn_fin_append, List.ofFn_congr hc]
  exact congrArg List.ofFn (funext fun i => (cls_append w hc hD i).symm)
end PositivityTheory.Rg.BcB.F.RS.JB
