-- Prove2me | solution 1 for PI.WittUnramWork.psi_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T11:21:23.324718+00:00
-- url     : https://prove2.me/submissions/9f9ee5c8-a1cf-4910-a69c-0358416c2c72

import Mathlib
import Definitions.hex_fe.hex_6b.Def_Formalism_PeriodIntegrals_WittUnram
import Definitions.hex_8a.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WittUnramified_PsiStep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WittUnramWork
open WittVector Finset
variable {p : ℕ} [hp : Fact p.Prime] {W k : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
  [Field k] [CharP k p] [PerfectRing k p]
namespace PI.WittUnramWork
theorem _root_.solution (ψ : W →+* WittVector p k) (res : W →+* k) (hres : Function.Surjective res)
    (h0 : ∀ x, (ψ x).coeff 0 = res x) (w : WittVector p k) :
    ∃ a : W, ∃ b : WittVector p k, w = ψ a + (p : WittVector p k) * b := by
  obtain ⟨a, ha⟩ := hres (w.coeff 0)
  refine ⟨a, ?_⟩
  by_cases hz : w - ψ a = 0
  · exact ⟨0, by rw [mul_zero, add_zero]; exact sub_eq_zero.mp hz⟩
  · obtain ⟨m, b, hb0, hb⟩ := WittVector.exists_eq_pow_p_mul (w - ψ a) hz
    have hc : (w - ψ a).coeff 0 = 0 := by
      have h3 := WittVector.add_coeff_zero (ψ a) (w - ψ a)
      rw [show ψ a + (w - ψ a) = w by abel, h0, ha] at h3
      linear_combination -h3
    have hm : m ≠ 0 := by
      rintro rfl
      apply hb0
      rw [pow_zero, one_mul] at hb
      rw [← hb]
      exact hc
    refine ⟨(p : WittVector p k) ^ (m - 1) * b, ?_⟩
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm), ← hb]
    ring
end PI.WittUnramWork
