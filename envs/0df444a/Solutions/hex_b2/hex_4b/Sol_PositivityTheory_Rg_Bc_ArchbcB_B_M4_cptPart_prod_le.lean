-- Prove2me | solution 1 for PositivityTheory.Rg.Bc.ArchbcB.B.M4.cptPart_prod_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:46:49.727656+00:00
-- url     : https://prove2.me/submissions/22a1f179-e5ac-445c-8562-f9dcc480523b

import Mathlib
import Definitions.hex_cf.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_OneCoset
import Definitions.hex_23.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_RelIndexNeZeroOfCompactOpen
import Definitions.hex_c7.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_TwistedOrbitalIntegralIndicatorInvIndex
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {G : Type} [Group G] [TopologicalSpace G]
namespace PositivityTheory.Rg.Bc.ArchbcB.B.M4
theorem _root_.solution {G' : Type} [Group G'] [TopologicalSpace G'] [T2Space G] [T2Space G']
    (T : Subgroup G) (T' : Subgroup G') : cptPart (T.prod T') ≤ (cptPart T).prod (cptPart T') := by
  unfold cptPart
  refine (Subgroup.closure_le _).2 ?_
  rintro ⟨t, t'⟩ ⟨htT, htc⟩
  obtain ⟨h1, h2⟩ := Subgroup.mem_prod.1 htT
  refine Subgroup.mem_prod.2 ⟨Subgroup.subset_closure ⟨h1, ?_⟩, Subgroup.subset_closure ⟨h2, ?_⟩⟩
  · have hC := htc.image continuous_fst
    refine hC.of_isClosed_subset isClosed_closure (closure_minimal ?_ hC.isClosed)
    intro y hy
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    exact ⟨(t, t') ^ k, subset_closure (Subgroup.zpow_mem_zpowers _ k), map_zpow (MonoidHom.fst G G') (t, t') k⟩
  · have hC := htc.image continuous_snd
    refine hC.of_isClosed_subset isClosed_closure (closure_minimal ?_ hC.isClosed)
    intro y hy
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    exact ⟨(t, t') ^ k, subset_closure (Subgroup.zpow_mem_zpowers _ k), map_zpow (MonoidHom.snd G G') (t, t') k⟩
end PositivityTheory.Rg.Bc.ArchbcB.B.M4
