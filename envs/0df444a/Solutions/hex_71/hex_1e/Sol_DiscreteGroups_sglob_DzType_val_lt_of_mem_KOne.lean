-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.val_lt_of_mem_KOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:41:54.592939+00:00
-- url     : https://prove2.me/submissions/71946b08-f17c-44eb-b9ee-c5aef1624b16

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_01.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsGenericDetRepTwo_461173a5118a9903
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_3e.hex_e7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenMat
import Theorems.hex_30.hex_b8.Thm_GlobalTheory_StepData_mem_KOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution {u : GL (Fin m) k} (hu : u ∈ KOne k (Fin m)) {i j : Fin m} (hij : i ≠ j) :
    valuation k ((u : Matrix (Fin m) (Fin m) k) i j) < 1 := by
  have := GlobalTheory.StepData.mem_KOne.1 hu i j
  simpa [Matrix.sub_apply, Matrix.one_apply_ne hij] using this
end DiscreteGroups.sglob.DzType
