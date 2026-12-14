-- Prove2me | solution 1 for GlobalTheory.LatValUnr.gamma_nat_add
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T21:07:48.643664+00:00
-- url     : https://prove2.me/submissions/86da6d75-a0e5-40b1-8963-fd629d04d8f1

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_73.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerIntegralValuationLowerBoundIffForallEmbeddiStatement
import Definitions.hex_1a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotDvdDiscrIffRamificationIdx
import Definitions.hex_fd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeValueIntegralityUnramifiedOfJetIntegralit
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory GlobalTheory.LatValUnr
theorem solution (k n : ℕ) (hk : 1 ≤ k) :
    Real.Gamma ((k : ℝ) + n) = ((k - 1).factorial : ℝ) * ∏ j ∈ Finset.range n, ((k : ℝ) + j) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, _root_.Finset.range_zero, _root_.Finset.prod_empty, mul_one]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    exact _root_.Real.Gamma_nat_eq_factorial j
  | succ n ih =>
    have hpos : (0:ℝ) < (k:ℝ) + n := by
      have : (1:ℝ) ≤ k := by exact_mod_cast hk
      positivity
    rw [_root_.Finset.prod_range_succ, Nat.cast_succ, ← add_assoc, _root_.Real.Gamma_add_one hpos.ne', ih]
    ring
