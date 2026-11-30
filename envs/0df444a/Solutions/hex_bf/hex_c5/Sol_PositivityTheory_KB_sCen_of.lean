-- Prove2me | solution 1 for PositivityTheory.KB.sCen_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:56:44.445248+00:00
-- url     : https://prove2.me/submissions/da0c3cf3-7fe7-4920-9de2-76b0061956d9

import Definitions.hex_9c.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_ContinuousOnPullbackCentralScalingSimplexParam
import Definitions.hex_fc.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_LamSApply
import Definitions.hex_49.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_ActLEqOfScalar
import Definitions.hex_2a.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_RealSmulPosSemidef
import Definitions.hex_8d.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_SCenOf
import Theorems.hex_bf.hex_6e.Thm_PositivityTheory_KB_CentralizerFixed_join
import Theorems.hex_d7.hex_b8.Thm_PositivityTheory_KB_CentralizerFixed_span_units
import Theorems.hex_7d.hex_82.Thm_PositivityTheory_KB_CentralizerFixed_tAv_of
import Theorems.hex_2d.hex_8a.Thm_PositivityTheory_KB_CentralizerFixed_tScal
import Theorems.hex_7a.hex_b5.Thm_PositivityTheory_KB_CentralizerFixed_tSimp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.KB
namespace PositivityTheory.KB
theorem _root_.solution (hEv : SEv) : SCen :=
  CentralizerFixed.join (fun L _ _ => CentralizerFixed.span_units (L := L)) CentralizerFixed.tScal CentralizerFixed.tSimp
    (CentralizerFixed.tAv_of CentralizerFixed.tScal CentralizerFixed.tSimp) hEv
end PositivityTheory.KB
