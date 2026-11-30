-- Prove2me | solution 1 for O3.TrialValid.traceExact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:54:02.697467+00:00
-- url     : https://prove2.me/submissions/d5b851d3-1a23-450b-93ce-bb4940f7951e

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_e0.hex_87.Def_O3_Oracle

set_option autoImplicit true
open O3
namespace O3
namespace TrialValid
theorem _root_.solution {report : TrialReport d}
    (h : TrialValid oracle gradientSize eps L R M D report) :
    TraceExact oracle report.observations := h.1
end TrialValid
end O3
