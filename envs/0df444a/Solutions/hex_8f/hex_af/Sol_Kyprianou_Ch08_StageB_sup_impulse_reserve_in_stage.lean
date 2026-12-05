-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sup_impulse_reserve_in_stage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:06:31.756177+00:00
-- url     : https://prove2.me/submissions/8d9a75fc-ba82-4183-b8bd-ed55a57ea33b

import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal

theorem solution {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (w : Ω)
    (x a d : ℝ) (hd : 0 < d) (t : ℝ≥0) (n : ℕ)
    (hlo : n = 0 ∨ tauPlus X (x + (n : ℝ) * d) w ≤ (t : WithTop ℝ≥0))
    (hhi : (t : WithTop ℝ≥0) < tauPlus X (x + ((n + 1 : ℕ) : ℝ) * d) w) :
    supImpulseReserve X x a d t w = a - x + X t w - (n : ℝ) * d := by
  let S : Set ℝ := {v : ℝ | ∃ m : ℕ, v = (m : ℝ) * d ∧
    (m = 0 ∨ tauPlus X (x + v) w ≤ (t : WithTop ℝ≥0))}
  have hn : (n : ℝ) * d ∈ S := ⟨n, rfl, hlo⟩
  have h (v : ℝ) (hv : v ∈ S) : v ≤ (n : ℝ) * d := by
    rcases hv with ⟨m, rfl, hm⟩
    by_contra! hb
    have hnm : n + 1 ≤ m := by
      apply Nat.succ_le_of_lt
      by_contra! hle
      have hle' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hle
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hle' hd.le)) hb
    have hmono (u v : ℝ) (huv : u ≤ v) : tauPlus X u w ≤ tauPlus X v w := by
      unfold tauPlus
      apply sInf_le_sInf
      rintro _ ⟨s, hs, rfl, hv⟩
      exact ⟨s, hs, rfl, huv.trans_lt hv⟩
    rcases hm with h0 | hm
    · omega
    · have he : x + ((n + 1 : ℕ) : ℝ) * d ≤ x + (m : ℝ) * d :=
        add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnm) hd.le) x
      exact (not_le_of_gt hhi) ((hmono _ _ he).trans hm)
  have he : sSup S = (n : ℝ) * d :=
    le_antisymm (csSup_le ⟨_, hn⟩ h) (le_csSup ⟨_, h⟩ hn)
  unfold supImpulseReserve supImpulsePayments
  change _ - sSup S = _
  rw [he]
