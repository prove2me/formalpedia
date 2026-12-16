-- Prove2me | solution 1 for GlobalTheory.JetMul.finite_jet_index
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T02:20:28.278934+00:00
-- url     : https://prove2.me/submissions/d223476c-80ac-43ba-9587-7098d56bcb35

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_82.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetRingReprMulPowerSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatJet
open scoped Classical
open GlobalTheory GlobalTheory.JetMul
theorem solution {I : Type} [Fintype I] {n : ℕ} : Finite (Idx I n) := by
  refine Finite.of_injective
    (fun ν : {ν : I → ℕ // ∑ i, ν i ≤ n + 1} => fun i => (⟨ν.1 i, Nat.lt_succ_of_le
      (le_trans (Finset.single_le_sum (fun j _ => Nat.zero_le (ν.1 j)) (Finset.mem_univ i)) ν.2)⟩ : Fin (n + 2))) ?_
  intro x y h
  apply Subtype.ext
  funext i
  have := congrFun h i
  simpa [Fin.ext_iff] using this
