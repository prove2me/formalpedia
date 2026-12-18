-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.locComm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T22:34:42.137692+00:00
-- url     : https://prove2.me/submissions/8161729f-08ca-4e85-83e1-90132f8f99fa

import Definitions.hex_05.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameL
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_42.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasCompactSupportTj
import Definitions.hex_ae.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PLocComm
import Theorems.hex_cf.hex_08.Thm_PositivityTheory_Rg_BcB_F_LocComm_lev_good
import Theorems.hex_78.hex_6d.Thm_P2M_PositivityTheory_Rg_BcB_F_LocComm_lev__good_7c92db9ea310
import Theorems.hex_e6.hex_39.Thm_PositivityTheory_Rg_BcB_F_LocComm_comm
import Theorems.hex_71.hex_45.Thm_PositivityTheory_Rg_BcB_F_LocComm_gen_m
import Theorems.hex_71.hex_19.Thm_PositivityTheory_Rg_BcB_F_LocComm_adj_m
import Theorems.hex_53.hex_2e.Thm_PositivityTheory_Rg_BcB_F_LocComm_generator_first_levi_position
import Theorems.hex_59.hex_e2.Thm_PositivityTheory_Rg_BcB_F_LocComm_generator_second_levi_position
import Theorems.hex_9c.hex_ad.Thm_PositivityTheory_Rg_BcB_F_LocComm_beta_m
import Theorems.hex_e1.hex_d0.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_adj
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_3f.hex_ff.Thm_Formalism_FourierDecayAlt_P_LEx1_adj
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d2.hex_ef.Thm_Formalism_FourierDecayAlt_P_LEx2_adj
import Theorems.hex_76.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx8_Sm_comm
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_16.hex_14.Thm_GlobalTheory_FinWeilO_IsLatRep_comm
import Theorems.hex_26.hex_08.Thm_GlobalTheory_FinWeil_IsHeis_comm
import Theorems.hex_78.hex_0f.Thm_GlobalTheory_LinPair_Model_comm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_5a.hex_e7.Thm_PI_StabSplit_Alg_comm
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
open LocComm
namespace PositivityTheory.Rg.BcB.F
theorem _root_.solution (h1 : IdemAlg) (h2 : SphComm) (h3 : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], LocOpUniformizer E) :
    LocComm := by
  intro E _ _ _ n d hd a ha L L' hL hL'
  have hg : ∀ {w : Pl E}, d.Good w → d.lev a w = K2 a (n - a) w := fun h => LocComm.lev_good d h
  have hg₂ : ∀ {w : Pl E}, d.Good w → d.lev₂ a w = K2 a (n - a) w := fun h => LocComm.lev₂_good d h
  have e0 : ∀ w, LocComm.Slot d a ha w (d.lev a w) ((d.eL a).s w) := fun w => Or.inl rfl
  have e1 : ∀ w, LocComm.Slot d a ha w (d.lev₂ a w) ((d.eL a).t w) := fun w => Or.inl rfl
  refine ⟨⟨fun w _ => ?_, fun w _ => ?_, funext fun w => ?_⟩, ⟨fun w _ => ?_, fun w _ => ?_, funext fun w => ?_⟩,
    ⟨fun w hw => LocComm.beta_m d h1 (h3 E) hd ha hw L (LocComm.gen_m d hL), fun w _ => ?_, funext fun w => ?_⟩,
    ⟨fun w hw => LocComm.beta_m d h1 (h3 E) hd ha hw L.adj (LocComm.adj_m d hL), fun w _ => ?_, funext fun w => ?_⟩⟩
  · show (fun x y => ∑ z, mconv (L.m w x z) (L'.m w z y)) = fun x y => ∑ z, mconv (L'.m w x z) (L.m w z y)
    rw [LocComm.gen_m d hL, LocComm.gen_m d hL']
  · exact (LocComm.comm d h1 h2 hd ha hg (LocComm.generator_first_levi_position d hL w) (LocComm.generator_first_levi_position d hL' w)).1
  · exact (LocComm.comm d h1 h2 hd ha hg₂ (LocComm.generator_second_levi_position d hL w) (LocComm.generator_second_levi_position d hL' w)).1
  · show (fun x y => ∑ z, mconv (L.m w x z) (L'.adj.m w z y)) = fun x y => ∑ z, mconv (L'.adj.m w x z) (L.m w z y)
    rw [LocComm.gen_m d hL, LocComm.adj_m d hL']
  · exact (LocComm.comm d h1 h2 hd ha hg (LocComm.generator_first_levi_position d hL w) (LocComm.generator_first_levi_position d hL' w)).2
  · exact (LocComm.comm d h1 h2 hd ha hg₂ (LocComm.generator_second_levi_position d hL w) (LocComm.generator_second_levi_position d hL' w)).2
  · exact (LocComm.comm d h1 h2 hd ha hg (e0 w) (LocComm.generator_first_levi_position d hL w)).1
  · exact (LocComm.comm d h1 h2 hd ha hg₂ (e1 w) (LocComm.generator_second_levi_position d hL w)).1
  · exact (LocComm.comm d h1 h2 hd ha hg (e0 w) (LocComm.generator_first_levi_position d hL w)).2
  · exact (LocComm.comm d h1 h2 hd ha hg₂ (e1 w) (LocComm.generator_second_levi_position d hL w)).2
end PositivityTheory.Rg.BcB.F
