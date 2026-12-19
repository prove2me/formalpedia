-- Prove2me | solution 1 for GlobalTheory.DeRhamHodgeTateGoodPrimes.onObj_aux3At_of_knownResults
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T17:35:32.102975+00:00
-- url     : https://prove2.me/submissions/3840f2fd-22d4-4486-b527-7bda655c86c8

import Mathlib
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_a4.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainStatementOfPrismaticStatement
import Definitions.hex_4c.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleModelCommutesStatement
import Definitions.hex_d2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConsStatementOfPrismaticStatement
import Definitions.hex_c0.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalAtOfLocalRootsStatement
import Definitions.hex_7e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStatementOfChainStatement
import Definitions.hex_2f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TermStatementOfAlterationStatement
import Definitions.hex_bb.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamMinusHodgeTateGoodPrimes
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_de.hex_85.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UniformizationBase_IsUnifBase_out
import Theorems.hex_85.hex_89.Thm_GlobalTheory_MixedLocalChains_globalHeightBound_iff_atGoodPrimes
import Theorems.hex_8e.hex_e9.Thm_GlobalTheory_ShFam_Pad_rootOf_lie
import Theorems.hex_b0.hex_3c.Thm_GlobalTheory_ShFam_Pad_rootOf_om
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_d8.hex_d9.Thm_GlobalTheory_T_admissible_model_commutes
import Theorems.hex_10.hex_2a.Thm_GlobalTheory_T_chain_statement_of_prismatic
import Theorems.hex_5f.hex_e6.Thm_GlobalTheory_T_cons_statement_of_prismatic
import Theorems.hex_48.hex_da.Thm_GlobalTheory_T_global_at_of_local_roots
import Theorems.hex_78.hex_21.Thm_GlobalTheory_T_local_statement_of_chain
import Theorems.hex_7f.hex_c7.Thm_GlobalTheory_T_term_statement_of_alteration
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.DeRhamHodgeTateGoodPrimes
namespace GlobalTheory.DeRhamHodgeTateGoodPrimes
theorem _root_.solution : HypothesesXH → Hypotheses2 → HypothesesH → GlobalTheory.Published.PrismaticDieudonnePerfd →
    OnObj fun _ O _ _ _ _ => DeRhamMinusHodgeTateGoodPrimesAt O.Y := by
  intro hX h₁ h₂ h₃ D O hO _ _ _ _ _
  refine (GlobalTheory.MixedLocalChains.globalHeightBound_iff_atGoodPrimes O.Y).2 fun p hp h2 hu hl => ?_
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨ι, _, w, W, hW, jc, z, hpin, hT⟩ := GlobalTheory.T.term_statement_of_alteration hX.y.alt h₁ h₂ D O hO p h2 hu hl
  refine GlobalTheory.T.global_at_of_local_roots D O.Y p ι w jc _ _ hu hT fun la => ⟨?_, ?_, ?_, ?_⟩
  · exact fun t τ ht => ⟨GlobalTheory.ShFam.Pad.rootOf_lie (z la) ht, GlobalTheory.ShFam.Pad.rootOf_om (z la) ht⟩
  · exact GlobalTheory.T.admissible_model_commutes D _ _ _ O.S O.κ p Fact.out (W la) (hW la) (z la) (jc la)
  · exact GlobalTheory.T.cons_statement_of_prismatic h₁ h₂ D O hO p h2 hu hl (W la) (hW la) (jc la) (hpin la) (z la)
  · exact GlobalTheory.T.local_statement_of_chain (GlobalTheory.T.chain_statement_of_prismatic hX h₁ h₂ h₃) D O hO p h2 hu hl (W la) (hW la) (jc la) (hpin la) (z la)
end GlobalTheory.DeRhamHodgeTateGoodPrimes
