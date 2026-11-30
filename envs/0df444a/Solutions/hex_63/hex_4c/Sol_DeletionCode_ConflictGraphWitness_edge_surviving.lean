-- Prove2me | solution 1 for DeletionCode.ConflictGraphWitness.edge_surviving
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T06:47:47.320183+00:00
-- url     : https://prove2.me/submissions/6b7104fd-8e7f-4743-908e-670048a94277

import Definitions.hex_99.hex_14.Def_DeletionCode_FiniteConflictGraph
import Definitions.hex_d1.hex_80.Def_DeletionCode_WordGraphWitness
import Definitions.hex_e9.hex_87.Def_DeletionCode_CircleHash
import Definitions.hex_a8.hex_09.Def_DeletionCode_ConflictGraphWitness
import Theorems.hex_ef.hex_33.Thm_DeletionCode_ConflictGraphWitness_edge_catalogue
import Theorems.hex_64.hex_de.Thm_DeletionCode_CircleHash_equal_hash_labels_survive


set_option autoImplicit true
open DeletionCode DeletionCode.ConflictGraphWitness
open Windows HeaderRecovery SignedSupport SignedRuleCount RuleSetGraph
open ConnectedBlocks AlignmentTrace WitnessCases
namespace DeletionCode.ConflictGraphWitness
theorem _root_.solution {t k n Q : ℕ} {H : Spectrum k →+ UnitAddCircle}
    (hQ : 2 ≤ Q) (hcoverage : SeparatedCoverage t k n)
    {x y : Vertex (n := n) t Q H} (hxy : (graph t Q H).Adj x y) :
    spectrum k y.val - spectrum k x.val ∈ surviving t Q H := by
  exact CircleHash.equal_hash_labels_survive H Q hQ (spectrum k x.val)
    (spectrum k y.val) hxy.2.2 (edge_catalogue hcoverage hxy)
end DeletionCode.ConflictGraphWitness
