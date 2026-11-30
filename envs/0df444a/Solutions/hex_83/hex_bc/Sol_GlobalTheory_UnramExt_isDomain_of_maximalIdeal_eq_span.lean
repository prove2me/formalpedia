-- Prove2me | solution 1 for GlobalTheory.UnramExt.isDomain_of_maximalIdeal_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:37:56.333434+00:00
-- url     : https://prove2.me/submissions/58e9ce33-ec48-49a8-8be5-8ad2c7f5d45f

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_dd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrResidueLiftIrreducible
import Theorems.hex_7c.hex_57.Thm_GlobalTheory_UnramExt_exists_unit_mul_pow
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.LN Polynomial
open GlobalTheory GlobalTheory.UnramExt
namespace GlobalTheory.UnramExt
theorem _root_.solution {V : Type} [CommRing V] [IsLocalRing V]
    [IsNoetherianRing V] {π : V} (hπ : maximalIdeal V = Ideal.span {π}) (hn : ∀ n : ℕ, π ^ n ≠ 0) :
    IsDomain V := by
  have : NoZeroDivisors V := by
    refine ⟨fun {a b} hab => ?_⟩
    by_contra h
    push_neg at h
    obtain ⟨n, u, hu, rfl⟩ := exists_unit_mul_pow hπ a h.1
    obtain ⟨m, w, hw, rfl⟩ := exists_unit_mul_pow hπ b h.2
    have : (u * w) * π ^ (n + m) = 0 := by rw [← hab]; ring
    exact hn (n + m) ((hu.mul hw).mul_right_eq_zero.1 this)
  exact NoZeroDivisors.to_isDomain V
end GlobalTheory.UnramExt
