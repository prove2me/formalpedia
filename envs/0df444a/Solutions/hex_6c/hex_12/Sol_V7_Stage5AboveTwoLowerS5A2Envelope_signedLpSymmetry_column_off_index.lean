-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.signedLpSymmetry_column_off_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:01:08.283997+00:00
-- url     : https://prove2.me/submissions/df67467f-0ec8-40c7-936a-8675e0d10c47

import Definitions.hex_95.hex_a1.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryLinearization
import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
import Theorems.hex_36.hex_2e.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpSymmetry_columns_disjoint
import Theorems.hex_76.hex_f4.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpColumnIndex_spec
import Theorems.hex_db.hex_42.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpColumnIndex_surjective

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} (hp : 2 < p)
    {Q Qdual : Point d → Point d} (hsym : SignedLpSymmetry p Q Qdual)
    {i : Fin d} {k : Fin d}
    (hk : k ≠ signedLpColumnIndex hp Q Qdual hsym i) :
    Q (coordinateUnit i) k = 0 := by
  obtain ⟨j, rfl⟩ := signedLpColumnIndex_surjective hp hsym k
  by_contra hnon
  have hij : i ≠ j := by
    intro hij
    subst j
    exact hk rfl
  have hdis := signedLpSymmetry_columns_disjoint hp hsym hij
    (signedLpColumnIndex hp Q Qdual hsym j)
  exact hdis.elim (fun hi ↦ hnon hi)
    (fun hj ↦ (signedLpColumnIndex_spec hp hsym j) hj)
end V7.Stage5AboveTwoLowerS5A2Envelope
