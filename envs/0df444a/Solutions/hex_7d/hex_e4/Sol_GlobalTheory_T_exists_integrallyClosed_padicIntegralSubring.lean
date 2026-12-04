-- Prove2me | solution 1 for GlobalTheory.T.exists_integrallyClosed_padicIntegralSubring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:38:21.476526+00:00
-- url     : https://prove2.me/submissions/b68343c6-bc50-47ee-9bba-a776d1f42ac4

import Mathlib
import Definitions.hex_6b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegrallyClosedPadicIntegralSubring
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_c1.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegrallyClosedPadicIntegralSubringStatement
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_93.hex_1f.Thm_GlobalTheory_QFam_exists_szRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF IsTauOf)
open ModularForm (E₄ E₆)
open GlobalTheory.LatVal (Sz)
open GlobalTheory.CMVal (latDisc)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (lam : algebraicClosure ℚ ℂ →+* ℂ_[l]), ∃ R : Subring ℂ, (∀ x, x ∈ R ↔ Sz l lam 0 x) ∧ ∀ x, IsIntegral R x → x ∈ R := by
  first | exact @GlobalTheory.QFam.exists_szRing | exact GlobalTheory.QFam.exists_szRing | (intros; apply GlobalTheory.QFam.exists_szRing <;> assumption)
end _root_.GlobalTheory.T
