-- Prove2me | solution 1 for GlobalTheory.NilpFiltration.charpoly_eq_charpoly_mapQ_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:55:13.482227+00:00
-- url     : https://prove2.me/submissions/248b8291-f28f-453f-8708-4df7d124f572

import Mathlib
import Definitions.hex_82.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TensorProductAction
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_64.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqQuotientCharpolyPow
import Theorems.hex_a5.hex_b8.Thm_GlobalTheory_NilpFiltration_charpoly_eq_quotient_charpoly_pow_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct nonZeroDivisors
open Polynomial
open GlobalTheory GlobalTheory.NilpFiltration
namespace GlobalTheory.NilpFiltration
theorem _root_.solution : ∀ (K : Type) [Field K] (X : Type) [AddCommGroup X] [Module K X]
    [FiniteDimensional K X]
    (t T : Module.End K X) (_ : Commute t T) (e : ℕ) (_ : 0 < e) (_ : t ^ e = 0)
    (_ : ∀ x, t x = 0 → x ∈ LinearMap.range (t ^ (e - 1)))
    (hT : LinearMap.range t ≤ (LinearMap.range t).comap T),
    LinearMap.charpoly T = (LinearMap.charpoly ((LinearMap.range t).mapQ (LinearMap.range t) T hT)) ^ e := by
  intro K _ X _ _ _ t T hc e he0 he hk hT
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he0.ne'
  exact charpoly_eq_quotient_charpoly_pow_succ K n X t T hc he (by simpa using hk) hT
end GlobalTheory.NilpFiltration
