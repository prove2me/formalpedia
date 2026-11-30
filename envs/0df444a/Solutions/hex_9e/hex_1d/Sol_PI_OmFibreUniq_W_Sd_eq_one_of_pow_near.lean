-- Prove2me | solution 1 for PI.OmFibreUniq.W.Sd.eq_one_of_pow_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:43:46.111908+00:00
-- url     : https://prove2.me/submissions/776af155-f257-4a6d-b7f7-fbaf3d4e9718

import Mathlib
import Definitions.hex_f1.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SmulMemHermR
import Definitions.hex_e3.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FundamentalEquivalence_FundamentalContinuity_AdelicIsomorphismStatement
import Definitions.hex_2e.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_AdditiveCharacterNontrivial
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.OmFibreUniq PI.OmFibreUniq.W PI.OmFibreUniq.W.Sd
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Topology
open scoped TensorProduct
namespace PI.OmFibreUniq.W.Sd
theorem _root_.solution (z : ℂ) (hz : ‖z‖ = 1) (h : ∀ k : ℕ, ‖z ^ k - 1‖ < 1) : z = 1 := by
  have key : ∀ w : ℂ, Complex.normSq w = 1 →
      Complex.normSq (w ^ 2 - 1) = Complex.normSq (w - 1) * (4 - Complex.normSq (w - 1)) := by
    intro w hw
    have e1 : w ^ 2 - 1 = (w - 1) * (w + 1) := by ring
    have e2 : Complex.normSq (w + 1) = 4 - Complex.normSq (w - 1) := by
      rw [Complex.normSq_add, Complex.normSq_sub, hw, Complex.normSq_one]; ring
    rw [e1, Complex.normSq_mul, e2]
  have hn : ∀ m : ℕ, Complex.normSq (z ^ (2 ^ m)) = 1 := fun m => by
    rw [map_pow, Complex.normSq_eq_norm_sq, hz]; simp
  have hlt : ∀ m : ℕ, Complex.normSq (z ^ (2 ^ m) - 1) < 1 := fun m => by
    have := h (2 ^ m)
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (z ^ 2 ^ m - 1)]
  have hge : ∀ m : ℕ, 3 ^ m * Complex.normSq (z - 1) ≤ Complex.normSq (z ^ (2 ^ m) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e : z ^ (2 ^ (m + 1)) = (z ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
      rw [e, key _ (hn m), pow_succ]
      have h0 := Complex.normSq_nonneg (z ^ 2 ^ m - 1)
      have h1 := hlt m
      nlinarith
  by_contra hne
  have hpos : 0 < Complex.normSq (z - 1) := Complex.normSq_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / Complex.normSq (z - 1)) (by norm_num : (1 : ℝ) < 3)
  have h1 := hge m
  have h2 := hlt m
  have h3 : 1 < 3 ^ m * Complex.normSq (z - 1) := by
    rw [div_lt_iff₀ hpos] at hm; linarith
  linarith
end PI.OmFibreUniq.W.Sd
