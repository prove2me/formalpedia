-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.lift_spectrum_union
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:00:47.488031+00:00
-- url     : https://prove2.me/submissions/831b44df-5405-43fb-821c-d47b12292b82

import Mathlib

namespace RLT136BL

def sg (b : Bool) : ℝ := if b then -1 else 1

lemma sg_xor (a b : Bool) : sg (xor a b) = sg a * sg b := by cases a <;> cases b <;> simp [sg]

theorem spectrum_union {V : Type} {d : ℕ} (f : Fin d → V → V) (β : V → Fin d → Bool) (lam : ℝ) :
    (∃ H : V × Bool → ℝ, H ≠ 0 ∧ ∀ x, ∑ j, H (f j x.1, xor x.2 (β x.1 j)) = lam * H x) ↔
    ((∃ h : V → ℝ, h ≠ 0 ∧ ∀ t, ∑ j, h (f j t) = lam * h t) ∨
     (∃ h : V → ℝ, h ≠ 0 ∧ ∀ t, ∑ j, sg (β t j) * h (f j t) = lam * h t)) := by
  constructor
  · rintro ⟨H, hH, hE⟩
    by_cases hs : (fun t => H (t, false) + H (t, true)) = 0
    · right
      refine ⟨fun t => H (t, false) - H (t, true), ?_, fun t => ?_⟩
      · intro h0; apply hH; funext ⟨t, b⟩
        have h1 := congrFun hs t; have h2 := congrFun h0 t
        simp only [Pi.zero_apply] at h1 h2
        cases b <;> simp <;> linarith
      · have e1 := hE (t, false); have e2 := hE (t, true)
        simp only at e1 e2
        rw [mul_sub, ← e1, ← e2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsj := congrFun hs (f j t)
        simp only [Pi.zero_apply] at hsj
        cases hb : β t j <;> simp [sg] <;> linarith
    · left
      refine ⟨fun t => H (t, false) + H (t, true), hs, fun t => ?_⟩
      have e1 := hE (t, false); have e2 := hE (t, true)
      simp only at e1 e2
      rw [mul_add, ← e1, ← e2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases β t j <;> simp; ring
  · rintro (⟨h, hh, hE⟩ | ⟨h, hh, hE⟩)
    · refine ⟨fun x => h x.1, fun h0 => hh (funext fun t => by simpa using congrFun h0 (t, false)),
        fun x => hE x.1⟩
    · refine ⟨fun x => sg x.2 * h x.1, fun h0 => hh (funext fun t => by
        simpa [sg] using congrFun h0 (t, false)), fun x => ?_⟩
      simp only [sg_xor]
      rw [show lam * (sg x.2 * h x.1) = sg x.2 * (lam * h x.1) by ring, ← hE x.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring

end RLT136BL

theorem solution :
    ∀ {V : Type} {d : ℕ} (f : Fin d → V → V) (β : V → Fin d → Bool) (lam : ℝ),
      (∃ H : V × Bool → ℝ, H ≠ 0 ∧ ∀ x, ∑ j, H (f j x.1, xor x.2 (β x.1 j)) = lam * H x) ↔
      ((∃ h : V → ℝ, h ≠ 0 ∧ ∀ t, ∑ j, h (f j t) = lam * h t) ∨
       (∃ h : V → ℝ, h ≠ 0 ∧ ∀ t, ∑ j, (if β t j then (-1 : ℝ) else 1) * h (f j t) = lam * h t)) := by
  intro V d f β lam
  exact RLT136BL.spectrum_union f β lam
