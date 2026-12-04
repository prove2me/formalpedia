-- Prove2me | solution 1 for GlobalTheory.AdmLoc.CycWitness.finrank_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:48:18.670093+00:00
-- url     : https://prove2.me/submissions/01322f15-e9fb-47df-8e3c-8abf867cc02e

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_fd.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ReindexedFiltrationComparison
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_87.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCycOInvPow
import Theorems.hex_f9.hex_50.Thm_GlobalTheory_AdmLoc_CycWitness_mem_of_tmul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmLoc GlobalTheory.AdmLoc.CycWitness
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Module TensorProduct
variable {G Qp LL R : Type} [Group G] [Field Qp] [Field LL] [Algebra Qp LL] [CommRing R] [Algebra Qp R]
namespace GlobalTheory.AdmLoc.CycWitness
theorem _root_.solution {r : R} (hr : r ≠ 0) :
    finrank LL ↥(Submodule.span LL {(1 : LL) ⊗ₜ[Qp] r}) = 1 :=
  finrank_span_singleton fun h => hr (mem_of_tmul_mem (LL := LL) (⊥ : Submodule Qp R) one_ne_zero
    (by rw [h]; exact zero_mem _))
end GlobalTheory.AdmLoc.CycWitness
