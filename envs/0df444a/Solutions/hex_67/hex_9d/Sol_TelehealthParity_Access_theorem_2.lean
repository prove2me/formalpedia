-- Prove2me | solution 1 for TelehealthParity.Access.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @YannFournier
-- created : 2026-12-14T14:08:41.508815+00:00
-- url     : https://prove2.me/submissions/ed402015-ee84-44b5-b61f-dcedebf8c6e7

import Mathlib
import Definitions.hex_0e.hex_89.Def_TelehealthParity_Access_Setting
import Definitions.hex_43.hex_c6.Def_TelehealthParity_Access_Equilibrium

open TelehealthParity.Access

theorem solution (p : Params) (hp : p.Standing) (q : ℝ) (hq : Admissible p q)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsBO p q θ ↔ θ ∈ Set.Icc 0 (thetaT p q) := by
  obtain ⟨hV, hcT, hcO, hτ, hh, hμ, hlam, hR, h2, h3⟩ := hp
  obtain ⟨hq0, hq1, hk0, hk1, hB, hcap, hLM⟩ := hq
  have hC : 0 < p.V - p.cO - p.τ := by
    have : 0 < p.h / p.μ := div_pos hh hμ
    linarith
  have hB1 : 0 < 1 / ((1 - q) * p.V - p.cT) := one_div_pos.2 hB
  have hC1 : 0 < 1 / (p.V - p.cO - p.τ) := one_div_pos.2 hC
  have ha : 0 < p.h / p.μ := div_pos hh hμ
  have hθT : thetaT p q = p.h / p.μ * (1 / ((1 - q) * p.V - p.cT)) := rfl
  have hθTpos : 0 < thetaT p q := by rw [hθT]; exact mul_pos ha hB1
  -- utility of the office at the "indifference" load
  have key_loadO : ∀ x : ℝ, loadO p q θ x 0 = (1 - θ) * p.μ - x * p.lam := by
    intro x; simp [loadO]
  have key_loadT : loadT p θ 0 = θ * p.μ := by simp [loadT]
  have key_utilT : ∀ x : ℝ, loadO p q θ x 0 = p.h / (p.V - p.cO - p.τ) → 0 < θ →
      utilT p q θ x 0 = (1 - q) * p.V - p.cT - p.h / (θ * p.μ) := by
    intro x hx hθ0
    unfold utilT
    rw [key_loadT, hx]
    have hCne : p.V - p.cO - p.τ ≠ 0 := ne_of_gt hC
    have hhne : p.h ≠ 0 := ne_of_gt hh
    have : p.h / (p.h / (p.V - p.cO - p.τ)) = p.V - p.cO - p.τ := by
      field_simp
    rw [this]; ring
  have key_utilO : ∀ x : ℝ, loadO p q θ x 0 = p.h / (p.V - p.cO - p.τ) →
      utilO p q θ x 0 = 0 := by
    intro x hx
    unfold utilO
    rw [hx]
    have hCne : p.V - p.cO - p.τ ≠ 0 := ne_of_gt hC
    have hhne : p.h ≠ 0 := ne_of_gt hh
    have : p.h / (p.h / (p.V - p.cO - p.τ)) = p.V - p.cO - p.τ := by
      field_simp
    rw [this]; ring
  have hmu' : p.h = p.h / p.μ * p.μ := by field_simp
  constructor
  · rintro ⟨πB, πO, hπB, hπO, hπ0, hπ1, hπ2, hsum, hBb, hOo, hTt⟩
    have hAvO : AvailO p q θ πO 0 := (hOo hπO).1
    have hu0 : 0 ≤ utilO p q θ πO 0 := (hOo hπO).2.1
    have hu1 : utilO p q θ πO 0 ≤ 0 := (hBb hπB).1 hAvO
    have hu : utilO p q θ πO 0 = 0 := le_antisymm hu1 hu0
    have hload : loadO p q θ πO 0 = p.h / (p.V - p.cO - p.τ) := by
      unfold utilO at hu
      have hl : 0 < loadO p q θ πO 0 := hAvO
      have : p.h / loadO p q θ πO 0 = p.V - p.cO - p.τ := by linarith
      field_simp at this ⊢
      linarith
    refine ⟨hθ.1, ?_⟩
    by_contra hcon
    have hlt : thetaT p q < θ := not_le.mp hcon
    have hθ0 : 0 < θ := lt_trans hθTpos hlt
    have hAvT : AvailT p q θ πO 0 := by
      refine ⟨?_, hAvO⟩
      rw [key_loadT]; exact mul_pos hθ0 hμ
    have h1 := (hBb hπB).2 hAvT
    rw [key_utilT πO hload hθ0] at h1
    have h3 : p.h / p.μ < θ * ((1 - q) * p.V - p.cT) := by
      have := hlt
      rw [hθT, mul_one_div, div_lt_iff₀ hB] at this
      exact this
    have h4 : p.h / (θ * p.μ) < (1 - q) * p.V - p.cT := by
      rw [div_lt_iff₀ (mul_pos hθ0 hμ)]
      have h5 : p.h < θ * ((1 - q) * p.V - p.cT) * p.μ := by
        have := mul_lt_mul_of_pos_right h3 hμ
        rwa [div_mul_cancel₀ _ (ne_of_gt hμ)] at this
      linarith
    linarith
  · rintro ⟨hθ0, hθle⟩
    have hCne : p.V - p.cO - p.τ ≠ 0 := ne_of_gt hC
    have hlamne : p.lam ≠ 0 := ne_of_gt hlam
    have hμne : p.μ ≠ 0 := ne_of_gt hμ
    set πO : ℝ := (1 - θ) * p.μ / p.lam - p.h / ((p.V - p.cO - p.τ) * p.lam) with hπO
    have hπOl : πO * p.lam = (1 - θ) * p.μ - p.h / (p.V - p.cO - p.τ) := by
      rw [hπO]; field_simp
    have hload : loadO p q θ πO 0 = p.h / (p.V - p.cO - p.τ) := by
      rw [key_loadO]; linarith
    -- πO > 0
    have hlt1 : thetaT p q < 1 - p.h / p.μ * (1 / (p.V - p.cO - p.τ)) := by
      rw [hθT]; linarith
    have hπOpos : 0 < πO := by
      have h6 : p.h / p.μ * (1 / (p.V - p.cO - p.τ)) < 1 - θ := by linarith
      have h7 : p.h / (p.V - p.cO - p.τ) < (1 - θ) * p.μ := by
        have := mul_lt_mul_of_pos_right h6 hμ
        have e : p.h / p.μ * (1 / (p.V - p.cO - p.τ)) * p.μ = p.h / (p.V - p.cO - p.τ) := by
          field_simp
        linarith
      have : 0 < πO * p.lam := by rw [hπOl]; linarith
      exact (mul_pos_iff_of_pos_right hlam).1 this
    have hθ1 : θ ∈ Set.Icc (0 : ℝ) 1 := hθ
    have heq : eqProp p q θ = (πO, 0) := by
      unfold eqProp
      simp only [hθle, ↓reduceIte]
      rfl
    have hacc : access p q θ = πO * p.lam := by
      simp [access, heq]
    have hLM' := hLM θ hθ1
    rw [hacc] at hLM'
    have hπOlt : πO < 1 := by
      by_contra hc
      have hc' : 1 ≤ πO := not_lt.mp hc
      nlinarith
    have hutT : 0 < θ → utilT p q θ πO 0 ≤ 0 := by
      intro hθ0'
      rw [key_utilT πO hload hθ0']
      have h8 : θ * ((1 - q) * p.V - p.cT) ≤ p.h / p.μ := by
        have := hθle
        rw [hθT, mul_one_div, le_div_iff₀ hB] at this
        exact this
      have h9 : ((1 - q) * p.V - p.cT) ≤ p.h / (θ * p.μ) := by
        rw [le_div_iff₀ (mul_pos hθ0' hμ)]
        have := mul_le_mul_of_nonneg_right h8 hμ.le
        rw [div_mul_cancel₀ _ hμne] at this
        linarith
      linarith
    have hAvO : AvailO p q θ πO 0 := by
      unfold AvailO
      rw [hload]; exact div_pos hh hC
    have huO : utilO p q θ πO 0 = 0 := key_utilO πO hload
    refine ⟨1 - πO, πO, by linarith, hπOpos, ?_⟩
    refine ⟨by linarith, hπOpos.le, le_refl _, by ring, ?_, ?_, ?_⟩
    · intro _
      refine ⟨fun _ => huO.le, ?_⟩
      rintro ⟨hT, _⟩
      rw [key_loadT] at hT
      exact hutT ((mul_pos_iff_of_pos_right hμ).1 hT)
    · intro _
      refine ⟨hAvO, huO.ge, ?_⟩
      rintro ⟨hT, _⟩
      rw [key_loadT] at hT
      rw [huO]
      exact hutT ((mul_pos_iff_of_pos_right hμ).1 hT)
    · intro h
      exact absurd h (lt_irrefl 0)
