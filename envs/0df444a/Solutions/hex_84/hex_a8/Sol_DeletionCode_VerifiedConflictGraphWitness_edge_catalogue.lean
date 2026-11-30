-- Prove2me | solution 1 for DeletionCode.VerifiedConflictGraphWitness.edge_catalogue
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T07:17:01.700196+00:00
-- url     : https://prove2.me/submissions/2fe6d372-f343-41ad-83b1-3550d580c39c

import Definitions.hex_a8.hex_09.Def_DeletionCode_ConflictGraphWitness
import Definitions.hex_94.hex_d2.Def_DeletionCode_BubbleCatalogue
import Definitions.hex_6d.hex_56.Def_DeletionCode_SeparatedTraceCoverage
import Definitions.hex_e1.hex_48.Def_DeletionCode_VerifiedConflictGraphWitness
import Theorems.hex_97.hex_f4.Thm_DeletionCode_VerifiedConflictGraphWitness_separated_coverage
import Theorems.hex_ef.hex_33.Thm_DeletionCode_ConflictGraphWitness_edge_catalogue


set_option autoImplicit true
open DeletionCode DeletionCode.VerifiedConflictGraphWitness
open Windows HeaderRecovery CatalogueWords AlignmentTrace
open ConflictGraphWitness SignedSupport SignedRuleCount RuleSetGraph WitnessCases
namespace DeletionCode.VerifiedConflictGraphWitness
theorem _root_.solution {t k n Q : ℕ} {H : Spectrum k →+ UnitAddCircle}
    {x y : Vertex (n := n) t Q H} (hxy : (graph t Q H).Adj x y) :
    ConnectedBlocks.CatalogueRule t k (spectrum k y.val - spectrum k x.val) :=
  ConflictGraphWitness.edge_catalogue (separated_coverage t k n) hxy
end DeletionCode.VerifiedConflictGraphWitness
