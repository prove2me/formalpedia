-- Prove2me | solution 2 for GlobalTheory.LoopC.RowGlue.mem_orth_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:21:48.698509+00:00
-- url     : https://prove2.me/submissions/0cc28a14-c8ac-44fc-ad71-365c82cfff39

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLattice
import Theorems.hex_50.hex_05.Thm_Formalism_MainNotions_hT_zero_of_mem_X
import Theorems.hex_9e.hex_45.Thm_Formalism_MainNotions_mem_orth_iff
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowGlue
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {L : LatV D}
namespace GlobalTheory.LoopC.RowGlue
theorem _root_.solution (he : F0.e = D.sp.hypE) (v : (hS D).V) :
    v ∈ orth (hS D) F0.X ↔ ∀ a, (hS D).hT (D.sp.hypE a) v = 0 := by
  rw [Formalism.MainNotions.mem_orth_iff, ← he]
  exact ⟨fun H a => H _ (Submodule.subset_span ⟨a, rfl⟩), Formalism.MainNotions.hT_zero_of_mem_X F0⟩
end GlobalTheory.LoopC.RowGlue
