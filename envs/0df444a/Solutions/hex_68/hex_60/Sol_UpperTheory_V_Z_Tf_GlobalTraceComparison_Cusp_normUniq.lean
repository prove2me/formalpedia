-- Prove2me | solution 1 for UpperTheory.V.Z.Tf.GlobalTraceComparison.Cusp.normUniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T02:06:32.940905+00:00
-- url     : https://prove2.me/submissions/a4786dd2-8eef-49c7-b8d8-ff8a9a915efa

import Definitions.hex_32.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_CuspidalContribution_LevShrink
import Definitions.hex_e0.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_CuspSupportOf
import Definitions.hex_bc.hex_67.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_IsoEq
import Definitions.hex_3b.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PStringStepB
import Definitions.hex_db.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_CuspidalContribution_NormUniq
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_59.hex_1b.Thm_PositivityTheory_Rg_Rs_StrStepB_absC_zero
import Theorems.hex_c3.hex_c9.Thm_PositivityTheory_Rg_Rs_StrStepB_eq_zero_of_iso_twist
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_bb.hex_09.Thm_UpperTheory_ConvolutionTheory_Dp_isoEq
import Theorems.hex_4a.hex_68.Thm_UpperTheory_V_TR_CuspSub_HasSat_twist
import Theorems.hex_00.hex_16.Thm_UpperTheory_V_TR_CuspSub_twist_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.LFun UpperTheory.V.Z.Tf.GlobalTraceComparison UpperTheory.V.Z.Tf.GlobalTraceComparison.Cusp
namespace UpperTheory.V.Z.Tf.GlobalTraceComparison.Cusp
theorem _root_.solution :
    NormUniq := by
  intro E _ _ _ N hN π π₀ z hπ h₀ e
  have hI : π.Iso (π₀.twist (Model.absC E z)) := Quotient.exact e.symm
  have hz : z = 0 := PositivityTheory.Rg.Rs.StrStepB.eq_zero_of_iso_twist hN hπ h₀ hI
  subst hz
  have e' := (UpperTheory.ConvolutionTheory.Dp.isoEq E N π (π₀.twist (Model.absC E 0))).1 hI
  rw [PositivityTheory.Rg.Rs.StrStepB.absC_zero, CuspSub.twist_one] at e'
  exact e'.symm
end UpperTheory.V.Z.Tf.GlobalTraceComparison.Cusp
