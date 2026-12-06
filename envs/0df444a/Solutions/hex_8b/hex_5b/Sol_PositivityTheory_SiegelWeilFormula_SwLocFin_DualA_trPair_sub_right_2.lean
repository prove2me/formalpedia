-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.SwLocFin.DualA.trPair_sub_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:23:38.211863+00:00
-- url     : https://prove2.me/submissions/d66027bc-b31d-47dd-b293-638e8e88d8cb

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_a9.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_AnnihilatorDuality
import Theorems.hex_21.hex_0e.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_trPair_add_right
import Theorems.hex_c0.hex_fd.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_trPair_neg_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter Topology
open scoped TensorProduct Matrix
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (R : Type) [CommRing R] [Algebra F R] {n : ℕ}
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
theorem _root_.solution (S T T' : Matrix (Fin n) (Fin n) (R ⊗[F] E)) :
    trPair R S (T - T') = trPair R S T - trPair R S T' := by
  rw [sub_eq_add_neg, trPair_add_right, trPair_neg_right, ← sub_eq_add_neg]
end PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
