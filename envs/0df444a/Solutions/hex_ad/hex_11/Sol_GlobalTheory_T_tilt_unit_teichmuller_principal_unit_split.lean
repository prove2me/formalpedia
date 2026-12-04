-- Prove2me | solution 1 for GlobalTheory.T.tilt_unit_teichmuller_principal_unit_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:31:42.840597+00:00
-- url     : https://prove2.me/submissions/30b93ef0-7e53-406e-8800-cf8ad60d84c5

import Mathlib
import Definitions.hex_79.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUnitTeichmullerPrincipalUnitSplit
import Definitions.hex_44.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisEqZeroOfForallDvd
import Definitions.hex_a5.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUnitTeichmullerPrincipalUnitSplitStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (x : Per.Fl l), IsUnit x → ∃ (ω x₁ : Per.Fl l) (N : ℕ), x = ω * x₁ ∧ GlobalTheory.LogU.InJ (Per.tm (x₁ ^ (l ^ N)) - 1) ∧ ∀ (g : Per.Gq l) (e : Per.Fl l), e.untilt = 1 → Per.σF g x = x * e → Per.σF g ω = ω := by
  first | (exact @GlobalTheory.LogU.teich_split) | (exact GlobalTheory.LogU.teich_split) | (intros; apply GlobalTheory.LogU.teich_split  <;> assumption)
end _root_.GlobalTheory.T
