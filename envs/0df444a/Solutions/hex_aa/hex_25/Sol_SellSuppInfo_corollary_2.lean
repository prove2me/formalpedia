-- Prove2me | solution 1 for SellSuppInfo.corollary_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:22:07.813498+00:00
-- url     : https://prove2.me/submissions/231be687-044e-464e-b5c7-93a889e043fa

import Theorems.hex_d0.hex_61.Thm_SellSuppInfo_theorem_2
import Theorems.hex_73.hex_c5.Thm_SellSuppInfo_fTwo_zero
open SellSuppInfo Set

theorem solution {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A)
    (πL πH : Signal Ω) (hHL : U D πH < U D πL) (hL : U D πL < Ubar D) :
    (∀ ρH : ℝ, 0 < ρH → ρH < 1 → ¬ ExclusionOptimal D πL πH ρH) ↔
      fRightDeriv0 D πL πH = 1 := by
  have h := theorem_2 D πL πH hHL hL
  let d := fRightDeriv0 D πL πH
  have hb : 0 < Vbar D πL := sub_pos.mpr hL
  have hd : 1 ≤ d := by
    apply le_csInf
    · exact ⟨_,Vbar D πL,⟨hb,le_rfl⟩,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      simp only [fTwo_zero,sub_zero]
      apply (le_div_iff₀ hx.1).2
      obtain ⟨_,hx',hle,hy⟩ := h.1.2.1 x ⟨hx.1.le,hx.2⟩
      linarith
  constructor
  · intro he
    apply le_antisymm _ hd
    by_contra! hh
    change 1 < d at hh
    have h₀ : 0 < 1/d := one_div_pos.mpr (by linarith)
    have h₁ : 1/d < 1 := (div_lt_one (by linarith)).mpr hh
    apply he (1/d) h₀ h₁
    apply (h.2.1.2 _ h₀ h₁).mpr
    change 1 ≤ 1/d*d
    rw [div_mul_cancel₀ _ (by linarith)]
  · intro hh ρ hρ hρ' he
    have hi := (h.2.1.2 ρ hρ hρ').mp he
    rw [hh,mul_one] at hi
    linarith
