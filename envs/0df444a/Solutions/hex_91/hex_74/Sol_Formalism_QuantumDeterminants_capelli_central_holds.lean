-- Prove2me | solution 1 for Formalism.QuantumDeterminants.capelli_central_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T16:52:05.78091+00:00
-- url     : https://prove2.me/submissions/c208d770-12dc-4477-9a3b-c85753b6fd78

import Definitions.hex_17.hex_d7.Def_Formalism_FormalDegreeBessel_StatementIO
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_9a.hex_e4.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_IOCentral
import Theorems.hex_e1.hex_47.Thm_Formalism_QuantumDeterminants_ioE_rep
import Theorems.hex_95.hex_99.Thm_Formalism_QuantumDeterminants_io_rep_mk
import Theorems.hex_cf.hex_72.Thm_Formalism_QuantumDeterminants_io_qminor_rep
import Theorems.hex_09.hex_84.Thm_Formalism_QuantumDeterminants_io_gl
import Theorems.hex_2e.hex_4a.Thm_Formalism_REAL_qDetCentral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.QuantumDeterminants
open Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.QuantumDeterminants
theorem _root_.solution : CapCentral := by
  intro n ε E _ _ f u c d g hf hg
  obtain ⟨x, hx⟩ := io_rep_mk (ε := ε) (E := E) hf
  have hq := qDetCentral (Module.End ℂ (ioS ε E)) n (ioE ε E) (io_gl ε E) u c d
  calc capelli ε u (EabV ε c d f) g
      = (qminor (ioE ε E) id id u (ioE ε E c d x) : IOPt ε → E) ⟨g, hg⟩ :=
        io_qminor_rep id id u (ioE_rep hx c d) g hg
    _ = (ioE ε E c d (qminor (ioE ε E) id id u x) : IOPt ε → E) ⟨g, hg⟩ :=
        congrArg (fun y : ioS ε E => (y : IOPt ε → E) ⟨g, hg⟩) (LinearMap.congr_fun hq x)
    _ = EabV ε c d (capelli ε u f) g := (ioE_rep (io_qminor_rep id id u hx) c d g hg).symm
end Formalism.QuantumDeterminants
