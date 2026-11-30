-- Prove2me | solution 1 for GlobalTheory.SgInf.FolnerSets.measurableSet_AA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:23:59.458083+00:00
-- url     : https://prove2.me/submissions/51998749-c49f-4e6d-a85b-074183ac6d1d

import Mathlib
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_a7.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootDilationNormalizesContractsUnipotentStatement
import Definitions.hex_17.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpenStatement
import Definitions.hex_66.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselUnitaryHaarUniqueStatement
import Definitions.hex_ab.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsFolnerSequenceBessel
import Theorems.hex_3c.hex_a7.Thm_GlobalTheory_SgInf_FolnerSets_isOpen_U

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.FolnerSets
variable {k r : ℕ}
namespace GlobalTheory.SgInf.FolnerSets
theorem _root_.solution {S : Set (Mat k r)} (hS : IsClosed S) (H : Set (Mat k r)) (t : ℝ) :
    MeasurableSet (AA S H t) := by
  have hc : IsClosed {x : Mt k r | Matrix.of x ∈ S} := hS
  exact hc.measurableSet.inter (isOpen_U H t).measurableSet
end GlobalTheory.SgInf.FolnerSets
