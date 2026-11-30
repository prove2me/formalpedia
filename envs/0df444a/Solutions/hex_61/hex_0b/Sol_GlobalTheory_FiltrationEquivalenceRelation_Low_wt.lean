-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.Low_wt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:49:42.252982+00:00
-- url     : https://prove2.me/submissions/b5ed309a-c7be-41a4-a752-3b9becc947e0

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
import Theorems.hex_a6.hex_56.Thm_GlobalTheory_FiltrationEquivalenceRelation_Low_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Ix p q → Ix p q → Module.End ℂ V} {U : Submodule ℂ V} {π : Module.End ℂ V}
namespace GlobalTheory.FiltrationEquivalenceRelation
theorem _root_.solution (h : Rep E) {Λ : Ix p q → ℝ} {u : V} (hu : Hw E Λ u) (ν : Ix p q → ℝ) (v : V)
    (hv' : v ∈ Low E u) (hv0 : v ≠ 0) (hv : Hw E ν v) : ν = Λ := by
  have h0 : ⟪v, u⟫_ℂ ≠ 0 := fun h0 => hv0 (Low_orth h hv hv' h0)
  funext a
  have := h.2.1 a a (sb_refl a) v u
  rw [hv.1, hu.1, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at this
  exact_mod_cast mul_right_cancel₀ h0 this
end GlobalTheory.FiltrationEquivalenceRelation
