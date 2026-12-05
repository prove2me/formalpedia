-- Prove2me | solution 1 for GlobalTheory.T.jacquet_multiplicity_pos_of_socle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:49:09.657751+00:00
-- url     : https://prove2.me/submissions/6656f669-fc68-4b3b-91e9-d8b9c3bdc9ca

import Mathlib
import Definitions.hex_90.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPosOfSocle
import Definitions.hex_23.hex_cf.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanNecTemp
import Definitions.hex_b6.hex_e6.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_PropsCos
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5f.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPosOfSocleStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_9b.hex_e3.Thm_GlobalTheory_CompanionTheory_SocleFrob_jm_ne_zero_of_isSocle
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_5f.hex_f3.Thm_GlobalTheory_DefLift_AllPlus_jm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (h N : ℕ) (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → (∀ a, 0 < (x a).1) → IsSocle π (prodIrr x hd) → Zc.jm x hd π ≠ 0 := by
  first | exact @GlobalTheory.CompanionTheory.SocleFrob.jm_ne_zero_of_isSocle | exact GlobalTheory.CompanionTheory.SocleFrob.jm_ne_zero_of_isSocle | (intros; apply GlobalTheory.CompanionTheory.SocleFrob.jm_ne_zero_of_isSocle <;> assumption)
end _root_.GlobalTheory.T
