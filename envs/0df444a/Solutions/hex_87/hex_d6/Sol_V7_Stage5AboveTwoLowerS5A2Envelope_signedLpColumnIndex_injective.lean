-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.signedLpColumnIndex_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:56:34.090717+00:00
-- url     : https://prove2.me/submissions/78ccca87-1393-4482-bfd9-942d561dfec4

import Definitions.hex_95.hex_a1.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryLinearization
import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
import Theorems.hex_36.hex_2e.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpSymmetry_columns_disjoint
import Theorems.hex_76.hex_f4.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpColumnIndex_spec

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} (hp : 2 < p)
    {Q Qdual : Point d → Point d} (hsym : SignedLpSymmetry p Q Qdual) :
    Function.Injective (signedLpColumnIndex hp Q Qdual hsym) := by
  intro i j hijIndex
  by_contra hij
  have hdis := signedLpSymmetry_columns_disjoint hp hsym hij
    (signedLpColumnIndex hp Q Qdual hsym i)
  rcases hdis with hi | hj
  · exact (signedLpColumnIndex_spec hp hsym i) hi
  · have hjs := signedLpColumnIndex_spec hp hsym j
    rw [← hijIndex] at hjs
    exact hjs hj
end V7.Stage5AboveTwoLowerS5A2Envelope
