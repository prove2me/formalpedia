-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.signedLpColumnIndex_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:00:51.056643+00:00
-- url     : https://prove2.me/submissions/2300104b-ac65-4da3-b237-1d3fb2b8bcb1

import Definitions.hex_95.hex_a1.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryLinearization
import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} (hp : 2 < p)
    {Q Qdual : Point d → Point d} (hsym : SignedLpSymmetry p Q Qdual)
    (i : Fin d) :
    Q (coordinateUnit i) (signedLpColumnIndex hp Q Qdual hsym i) ≠ 0 :=
  Classical.choose_spec (Function.ne_iff.mp
    (signedLpSymmetry_column_ne_zero hp hsym i))
end V7.Stage5AboveTwoLowerS5A2Envelope
