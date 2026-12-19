-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Dp.atInj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T03:02:04.122612+00:00
-- url     : https://prove2.me/submissions/0fb92b79-7b9a-43a1-b5c1-9c365d2a884d

import Definitions.hex_78.hex_04.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ExCusp
import Definitions.hex_84.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ExSummand
import Definitions.hex_d0.hex_5d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SSatIff
import Definitions.hex_0c.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_StrongMultiplicityOne_Strong
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_03.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DefsObj
import Definitions.hex_8a.hex_d6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_AtInj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_45.hex_b0.Thm_GroundTheory_Automorphic_UnitaryRep_map_injective
import Theorems.hex_ac.hex_89.Thm_UpperTheory_ConvolutionTheory_Dp_exCusp
import Theorems.hex_00.hex_ab.Thm_UpperTheory_ConvolutionTheory_Dp_exSummand
import Theorems.hex_ce.hex_65.Thm_UpperTheory_ConvolutionTheory_Dp_sSatIff
import Theorems.hex_72.hex_45.Thm_UpperTheory_V_Af_strongMultOneC
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open GlobalTheory.CuspRep (CuspSub GA Af Ad finGL locGL)
open UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Dp UpperTheory.V
namespace UpperTheory.ConvolutionTheory.Dp
theorem _root_.solution :
    UpperTheory.ConvolutionTheory.Dp.AtInj := by
  intro E _ _ _ n μ _ V V' hV hV' S hS t h h'
  obtain ⟨π, hπ, -⟩ := exCusp E n μ V hV
  obtain ⟨π', hπ', -⟩ := exCusp E n μ V' hV'
  have e : π = π' := by
    refine GlobalTheory.CuspRep.CuspSub.ext (UpperTheory.V.Af.strongMultOneC E n π π' ?_)
    filter_upwards [hS.compl_mem_cofinite] with w hw
    obtain ⟨B, hB, h1⟩ := (sSatIff E n μ π V hπ w _).1 (h w hw)
    obtain ⟨B', hB', h2⟩ := (sSatIff E n μ π' V' hπ' w _).1 (h' w hw)
    have : B' = B := Multiset.map_injective (fun a b e => Units.ext e) (hB'.symm.trans hB)
    subst this
    exact ⟨B', h1, h2⟩
  subst e
  rw [((exSummand E n μ π V).1 hπ).2, ((exSummand E n μ π V').1 hπ').2]
end UpperTheory.ConvolutionTheory.Dp
