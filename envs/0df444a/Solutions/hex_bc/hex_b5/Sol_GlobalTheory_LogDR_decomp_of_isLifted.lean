-- Prove2me | solution 1 for GlobalTheory.LogDR.decomp_of_isLifted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:30:30.391694+00:00
-- url     : https://prove2.me/submissions/32e96436-905c-46e0-b31d-95909a3e57a2

import Mathlib
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLifted
import Definitions.hex_a7.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CechFam
import Definitions.hex_65.hex_08.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_CechLogFormsFrobeniusLiftStatement
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RoundedTwistLocalEquationChartStatement
import Definitions.hex_c6.hex_6d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_LogSectionsDifferentialClosedStatement
import Definitions.hex_4b.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_CartierOperatorLogSectionsStatement
import Definitions.hex_48.hex_ee.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_FrobeniusDecompositionOfLift
import Theorems.hex_ce.hex_fe.Thm_GlobalTheory_LogDR_mem_inter_iff
import Theorems.hex_3a.hex_26.Thm_GlobalTheory_T_cartier_operator_log_sections
import Theorems.hex_b5.hex_78.Thm_GlobalTheory_T_cech_log_forms_frobenius_lift
import Theorems.hex_d7.hex_9f.Thm_GlobalTheory_T_log_sections_differential_closed
import Theorems.hex_6f.hex_d5.Thm_GlobalTheory_T_roundedTwist_localEquation_chart
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.DI GlobalTheory.LogDR GlobalTheory.Cartier
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
namespace GlobalTheory.LogDR
theorem _root_.solution (p : ℕ) [Fact p.Prime] {X : Scheme.{0}} [IsIntegral X] [CharP X.functionField p]
    {C : Type} [Fintype C] {E : C → CartierDiv X} {n : ℕ} {ι : Type} [LinearOrder ι] (𝒜 : SncAtlas E n ι)
    (hn : n < p) (hL : IsLifted p (suppAll E) 𝒜.U 𝒜.x) : Decomp p 𝒜 := by
  intro G r hr a b hH
  exact GlobalTheory.T.cech_log_forms_frobenius_lift p (suppAll E) 𝒜.U 𝒜.x (inter 𝒜.U) G (p • G + ∑ c, r c • E c) hn 𝒜.gen
    (fun i => ((𝒜.chart i).chart _ (𝒜.gen i)).coord)
    (fun s _ y => mem_inter_iff 𝒜.U s y) hL
    (GlobalTheory.T.roundedTwist_localEquation_chart p 𝒜 G r hr).1
    (fun q s η hη => GlobalTheory.T.log_sections_differential_closed p 𝒜 G r hr q (inter 𝒜.U s) η hη)
    (fun s j hj γ hγ => GlobalTheory.T.cartier_operator_log_sections p 𝒜 G r hr s j hj γ hγ)
    a b hH
end GlobalTheory.LogDR
