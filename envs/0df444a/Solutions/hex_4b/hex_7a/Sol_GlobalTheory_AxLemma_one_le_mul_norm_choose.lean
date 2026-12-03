-- Prove2me | solution 1 for GlobalTheory.AxLemma.one_le_mul_norm_choose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T06:45:58.657763+00:00
-- url     : https://prove2.me/submissions/d242c257-f0b0-4787-b921-1ba17bfe8d2b

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_5f.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRootNormSubPowLe
import Definitions.hex_a9.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedOrbitHasNearbyFixedPoint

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
open Polynomial
open GlobalTheory GlobalTheory.AxLemma
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.AxLemma
theorem _root_.solution (n q : ℕ) (hn : 0 < n) (hq : q ≤ n) :
    1 ≤ (n : ℝ) * ‖((n.choose q : ℕ) : Om l)‖ := by
  have hl : l.Prime := Fact.out
  have h0 : n.choose q ≠ 0 := (Nat.choose_pos hq).ne'
  have h1 : ((n.choose q : ℕ) : Om l) = algebraMap ℚ_[l] (Om l) ((n.choose q : ℕ) : ℚ_[l]) := by
    rw [map_natCast]
  rw [h1, norm_algebraMap', Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast h0),
    Padic.valuation_natCast, zpow_neg, zpow_natCast]
  have h2 := Nat.pow_factorization_choose_le (p := l) (k := q) hn
  rw [Nat.factorization_def _ hl] at h2
  have h3 : (0 : ℝ) < (l : ℝ) ^ padicValNat l (n.choose q) := by
    have := hl.pos
    positivity
  rw [← div_eq_mul_inv, le_div_iff₀ h3, one_mul]
  exact_mod_cast h2
end GlobalTheory.AxLemma
