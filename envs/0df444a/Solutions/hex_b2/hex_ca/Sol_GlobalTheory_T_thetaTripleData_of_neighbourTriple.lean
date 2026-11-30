-- Prove2me | solution 1 for GlobalTheory.T.thetaTripleData_of_neighbourTriple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:07:27.375921+00:00
-- url     : https://prove2.me/submissions/e577bd38-4909-48b0-9721-5c85b7d35c06

import Mathlib
import Definitions.hex_0d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleDataOfNeighbourTriple
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_8e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleDataOfNeighbourTripleStatement
import Theorems.hex_bd.hex_b4.Thm_GlobalTheory_TriangleColumns_triDat_of_tri


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), cc ≠ ⊥ → δ ≠ 0 → ∀ (N N' : ℕ) (P : Ideal (𝓞 D.host.E)), P.IsMaximal → ∀ A B C : Lat D N', Tri D P A B C → TriDat D (tor0 D cc δ) (La D (tor0 D cc δ) (stdL D N) A) (La D (tor0 D cc δ) (stdL D N) B) (La D (tor0 D cc δ) (stdL D N) C) P N := by
  first | exact @GlobalTheory.TriangleColumns.triDat_of_tri | exact GlobalTheory.TriangleColumns.triDat_of_tri | (intros; apply GlobalTheory.TriangleColumns.triDat_of_tri <;> assumption)
end _root_.GlobalTheory.T
