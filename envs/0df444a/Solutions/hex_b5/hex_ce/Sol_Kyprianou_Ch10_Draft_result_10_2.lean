-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.result_10_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T17:12:52.533599+00:00
-- url     : https://prove2.me/submissions/c64791d6-1ce2-4368-a1ff-ee851abfda7b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_39.hex_0d.Thm_Kyprianou_Ch10_Draft_result_10_2_forward
import Theorems.hex_c6.hex_1f.Thm_Kyprianou_Ch10_Draft_result_10_2_reverse

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

/-- Theorem 10.2 (two-way Lamperti) is reduced to its two directions.
The forward child constructs the CSBP as the Lamperti time change of the
killed spectrally positive Levy process on the same space; the reverse child
constructs, for an arbitrary CSBP, the coupled extension carrying the Levy
process whose killed time change recovers it. The certificate
`theorem10_2_complete_extended` is by definition the conjunction of the two
direction Props, so the assembly is the anonymous constructor. -/
theorem solution : Kyprianou.Ch10.StageD1Certificates.certTheorem10_2 := by
  intro Ω m X kill T
  exact ⟨Kyprianou.Ch10.Draft.result_10_2_forward Ω m X kill T,
    Kyprianou.Ch10.Draft.result_10_2_reverse T⟩
