-- Prove2me | solution 1 for UpperTheory.GalN.V.WinC.map_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:19:03.101849+00:00
-- url     : https://prove2.me/submissions/9fb70a0e-396f-427c-80ef-e72df03344b6

import Mathlib
import Definitions.hex_19.hex_21.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_SumThree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V
namespace UpperTheory.GalN.V
namespace WinC
theorem _root_.solution {c s : ℝ} {B : Multiset ℂ} (h : WinC c s B) (hc : 0 < c) (hs : 0 < s) : WinC c⁻¹ s (B.map (·⁻¹)) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hx
    beta_reduce
    obtain ⟨l, r⟩ := h1 b hb
    have hbpos : 0 < ‖b‖ := by
      by_contra hh
      push_neg at hh
      nlinarith [norm_nonneg b]
    rw [norm_inv]
    constructor
    · rw [← sub_pos]
      have e : s * ‖b‖⁻¹ - c⁻¹ = (s * c - ‖b‖) / (‖b‖ * c) := by
        field_simp
      rw [e]
      exact div_pos (by linarith) (mul_pos hbpos hc)
    · rw [← sub_pos]
      have e : s * c⁻¹ - ‖b‖⁻¹ = (s * ‖b‖ - c) / (‖b‖ * c) := by
        field_simp
      rw [e]
      exact div_pos (by linarith) (mul_pos hbpos hc)
  · rw [Multiset.prod_map_inv, Multiset.map_id', norm_inv, h2, Multiset.card_map, inv_pow]
end WinC
end UpperTheory.GalN.V
