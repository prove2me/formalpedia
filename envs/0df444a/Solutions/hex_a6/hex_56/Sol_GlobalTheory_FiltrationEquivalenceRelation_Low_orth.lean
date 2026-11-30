-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.Low_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:47:51.500426+00:00
-- url     : https://prove2.me/submissions/1e0a8587-cb7a-4598-9d25-3d853004414d

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
import Theorems.hex_a4.hex_07.Thm_GlobalTheory_FiltrationEquivalenceRelation_Low_le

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
theorem _root_.solution (h : Rep E) {u v : V} {ν : Ix p q → ℝ} (hv : Hw E ν v) (hv' : v ∈ Low E u)
    (h0 : ⟪v, u⟫_ℂ = 0) : v = 0 := by
  have : Low E u ≤ (ℂ ∙ v)ᗮ := Low_le (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h0)
    fun a b hab x _ => by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← h.2.1 a b (posC_sb hab),
        hv.2 a b hab, inner_zero_left]
  have := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (this hv')
  rwa [inner_self_eq_zero] at this
end GlobalTheory.FiltrationEquivalenceRelation
