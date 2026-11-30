-- Prove2me | solution 1 for GlobalTheory.T.mem_coboundaries_of_herrPair_coboundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:41:58.389522+00:00
-- url     : https://prove2.me/submissions/9fdb595b-c4b7-448a-80c1-25914ba919a3

import Mathlib
import Definitions.hex_1a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCoboundariesOfHerrPairCoboundary
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCoboundariesOfHerrPairCoboundaryStatement
import Theorems.hex_bf.hex_dd.Thm_GlobalTheory_TopSteps_mem_cob_of_repr_mem_herrB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k G : Type} [Field k] [Group G] {l n : ℕ} [Fact l.Prime] [CharP k l] [NeZero n] {R : RingPG k l} (F : DFun R n G) (A : Ob k G) (z : G → Fin A.m → k) (b g : ZMod n → Vc k A.m), Repr F A z b g → (b, g) ∈ herrB (F.D A) → z ∈ cob A := by
  first | exact @GlobalTheory.TopSteps.mem_cob_of_repr_mem_herrB | exact GlobalTheory.TopSteps.mem_cob_of_repr_mem_herrB | (intros; apply GlobalTheory.TopSteps.mem_cob_of_repr_mem_herrB <;> assumption)
end _root_.GlobalTheory.T
