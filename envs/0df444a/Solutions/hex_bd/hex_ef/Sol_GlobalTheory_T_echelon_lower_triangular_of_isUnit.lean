-- Prove2me | solution 1 for GlobalTheory.T.echelon_lower_triangular_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:22:35.71719+00:00
-- url     : https://prove2.me/submissions/3896b120-16f8-4141-affe-9fe881ddcae3

import Mathlib
import Definitions.hex_db.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EchelonLowerTriangularOfIsUnit
import Mathlib
import Definitions.hex_5a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EchelonLowerTriangularOfIsUnitStatement
import Theorems.hex_ef.hex_bb.Thm_GlobalTheory_echelon_lowerTriangular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [Field K] (m : ℕ) (M : Matrix (Fin m) (Fin m) K), IsUnit M → ∃ (g : Matrix (Fin m) (Fin m) K) (s : Fin (m.choose 2) → K), IsUnit g ∧ g.transpose.BlockTriangular id ∧ ∀ i j, (g * M) i j = 0 ∨ (g * M) i j = 1 ∨ (g * M) i j ∈ Set.range s := by
  first | exact @GlobalTheory.echelon_lowerTriangular | exact GlobalTheory.echelon_lowerTriangular | (intros; apply GlobalTheory.echelon_lowerTriangular <;> assumption)
end _root_.GlobalTheory.T
