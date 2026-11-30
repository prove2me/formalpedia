-- Prove2me | solution 1 for GlobalTheory.T.shintani_lift_kills_product_of_cusp_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:32:10.604968+00:00
-- url     : https://prove2.me/submissions/eccdf303-c239-4592-bb22-cfd987dd1660

import Mathlib
import Definitions.hex_ec.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGermBaseChange
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_8e.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftKillsProductOfCuspForms
import Theorems.hex_57.hex_9e.Thm_GlobalTheory_Shin_DescentAll_kills_liftAll


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F F' : Type) [Field F] [Field F'] [Algebra F F'] [Finite F'] (s : F' ≃ₐ[F] F'), (Module.finrank F F').Prime → s ≠ 1 → ∀ (ι : AlgebraicClosure F →ₐ[F] AlgebraicClosure F') (θ : AlgebraicClosure F' →* ℂ), (∀ x y : AlgebraicClosure F', x ≠ 0 → y ≠ 0 → θ x = θ y → x = y) → ∀ L : List (ℕ × ℕ), (∀ p ∈ L, 0 < p.1 ∧ Reg (Nat.card F) p.1 p.2) → ∀ n, n = deg L → Kills (shLift s (J (pullθ ι θ) L n)) (J θ (liftAll (Nat.card F) (Module.finrank F F') L) n) := by
  first | (exact @GlobalTheory.Shin.DescentAll.kills_liftAll) | (exact GlobalTheory.Shin.DescentAll.kills_liftAll) | (intros; apply GlobalTheory.Shin.DescentAll.kills_liftAll  <;> assumption)
end _root_.GlobalTheory.T
