-- Prove2me | solution 1 for RockafellianRelax.Supplement.proposition_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:26:50.37339+00:00
-- url     : https://prove2.me/submissions/7bc359fc-17dd-45f7-8880-e1c26a462ec6

import Mathlib
import Definitions.hex_0c.hex_80.Def_RockafellianRelax_IsRockafellian
import Definitions.hex_a0.hex_3b.Def_RockafellianRelax_IsExact
import Definitions.hex_59.hex_dc.Def_RockafellianRelax_IsStrictlyExact
import Definitions.hex_36.hex_73.Def_RockafellianRelax_minValue
import Definitions.hex_8a.hex_51.Def_RockafellianRelax_Supplement_normPenalty

open RockafellianRelax
open RockafellianRelax.Supplement

/-- **Proposition 3.5 (exactness from calmness).** Royset, Chen & Eckstrand, arXiv:2204.04762v4, Proposition 3.5, p.8: "Suppose that
f : ℝᵐ × ℝⁿ → R̄ is a Rockafellian for (3.1). Let ‖·‖ be an arbitrary norm on ℝᵐ. For any
θ ∈ [0, ∞), the function given by fθ(u, x) = f(u, x) + θ‖u‖ is also a Rockafellian for (3.1). If
there is θ̄ ∈ [0, ∞) such that 𝒱(u) ≥ 𝒱(0) − θ̄‖u‖ ∀u ∈ ℝᵐ, (3.6) then fθ is exact, supported by
ȳ = 0 as long as θ ≥ θ̄. The exactness is strict if θ > θ̄ and 𝒱(0) ∈ ℝ."

**Formalization Note.** An arbitrary norm is a `Seminorm ℝ (Fin m → ℝ)` that vanishes only at `0`.
The first claim does not assume (3.6). `𝒱(0) ∈ ℝ` is `≠ ⊤ ∧ ≠ ⊥` in `EReal`. -/
theorem solution {m n : ℕ} (φ : (Fin n → ℝ) → EReal)
    (f : (Fin m → ℝ) × (Fin n → ℝ) → EReal) (hf : IsRockafellian f φ)
    (N : Seminorm ℝ (Fin m → ℝ)) (hN : ∀ u, N u = 0 → u = 0) :
    (∀ θ : ℝ, 0 ≤ θ → IsRockafellian (normPenalty f N θ) φ) ∧
      ∀ θbar : ℝ, 0 ≤ θbar →
        (∀ u : Fin m → ℝ, minValue f 0 - ((θbar * N u : ℝ) : EReal) ≤ minValue f u) →
        (∀ θ : ℝ, θbar ≤ θ → IsExact (normPenalty f N θ) φ 0) ∧
          (∀ θ : ℝ, θbar < θ → minValue f 0 ≠ ⊤ ∧ minValue f 0 ≠ ⊥ →
            IsStrictlyExact (normPenalty f N θ) φ 0) := by
              have hR : ∀ θ : ℝ, IsRockafellian (normPenalty f N θ) φ := by
                intro θ x
                simp [normPenalty, hf x]
              have h0 : ∀ θ : ℝ, minValue (normPenalty f N θ) 0 = minValue f 0 := by
                intro θ
                simp [minValue, normPenalty]
              have hlow : ∀ θ : ℝ, ∀ u, minValue f u + ((θ * N u : ℝ) : EReal) ≤ minValue (normPenalty f N θ) u := by
                intro θ u
                unfold minValue normPenalty
                refine le_iInf fun x => ?_
                gcongr
                exact iInf_le (fun x => f (u, x)) x
              refine ⟨fun θ _ => hR θ, fun θbar hθbar hcalm => ⟨fun θ hθ => ⟨hR θ, fun u => ?_⟩, fun θ hθ hV => ⟨hR θ, fun u hu => ?_⟩⟩⟩
              · rw [h0, zero_dotProduct, EReal.coe_zero, add_zero]
                have h1 : minValue f 0 ≤ minValue f u + ((θbar * N u : ℝ) : EReal) :=
                  (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).1 (hcalm u)
                refine h1.trans (le_trans ?_ (hlow θ u))
                gcongr
              · rw [h0, zero_dotProduct, EReal.coe_zero, add_zero]
                have hNu : 0 < N u := lt_of_le_of_ne (apply_nonneg N u) (fun h => hu (hN u h.symm))
                have hlt : θbar * N u < θ * N u := mul_lt_mul_of_pos_right hθ hNu
                obtain ⟨v, hv⟩ : ∃ v : ℝ, minValue f 0 = (v : EReal) := by
                  induction h : minValue f 0 using EReal.rec with
                  | bot => exact absurd h hV.2
                  | top => exact absurd h hV.1
                  | coe v => exact ⟨v, rfl⟩
                have h2 := hcalm u
                rw [hv] at h2 ⊢
                have h3 : ((v : EReal) - ((θbar * N u : ℝ) : EReal)) + ((θ * N u : ℝ) : EReal) ≤
                    minValue f u + ((θ * N u : ℝ) : EReal) := by gcongr
                refine lt_of_lt_of_le ?_ (le_trans h3 (hlow θ u))
                rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_lt_coe_iff]
                linarith
