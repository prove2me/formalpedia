-- Prove2me | solution 1 for ReputationExit.regime_patience_extremal_actions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:48:20.825042+00:00
-- url     : https://prove2.me/submissions/6ca80e1f-3f8b-4025-bb8b-369855ca50f7

import Theorems.hex_99.hex_23.Thm_ReputationExit_regime_patience_effect

set_option autoImplicit false



namespace ReputationExit.RPXAux

open ReputationExit MeasureTheory Set Filter Topology

/-- Extremal elements of sets ordered by the strong set order are ordered. -/
theorem greatest_le {S T : Set ℝ} (h : StrongSetLE S T) {s t : ℝ} (hs : IsGreatest S s)
    (ht : IsGreatest T t) : s ≤ t := by
  have := ht.2 (h s hs.1 t ht.1).2
  exact le_trans le_sup_left this

theorem least_le {S T : Set ℝ} (h : StrongSetLE S T) {s t : ℝ} (hs : IsLeast S s)
    (ht : IsLeast T t) : s ≤ t := by
  have := hs.2 (h s hs.1 t ht.1).1
  exact le_trans this inf_le_right

theorem main (G : RegimeGame)
    (hLip : ∃ Lp : ℝ, ∀ s t, |G.p s - G.p t| ≤ Lp * |s - t|)
    (hdiff : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ b, HasStrictDerivAt (fun θ => Real.log (G.p θ)) b θ)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ))
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi)
    (hκ : ∀ c ∈ ({0} ∪ Set.Icc clo chi : Set ℝ), G.kappa c ≤ 1) :
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∀ δ₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ δ₂ ∈ Set.Ioo (0 : ℝ) 1, δ₁ ≤ δ₂ → ∀ c₁ c₂ : ℝ,
        (IsGreatest ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₁) c₁ →
          IsGreatest ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₂) c₂ →
          c₁ ≤ c₂) ∧
        (IsLeast ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₁) c₁ →
          IsLeast ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₂) c₂ →
          c₁ ≤ c₂) := by
  obtain ⟨ςt, hςt, h⟩ := regime_patience_effect G hLip hdiff hvar clo chi hclo hchi hκ
  refine ⟨ςt, hςt, fun ς hς hA3 δ₁ h₁ δ₂ h₂ hle c₁ c₂ => ?_⟩
  have hS := h ς hς hA3 δ₁ h₁ δ₂ h₂ hle
  exact ⟨fun a b => greatest_le hS a b, fun a b => least_le hS a b⟩

end ReputationExit.RPXAux


open MeasureTheory Set Filter Topology ReputationExit in
theorem solution (G : RegimeGame)
    (hLip : ∃ Lp : ℝ, ∀ s t, |G.p s - G.p t| ≤ Lp * |s - t|)
    (hdiff : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ b, HasStrictDerivAt (fun θ => Real.log (G.p θ)) b θ)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ))
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi)
    (hκ : ∀ c ∈ ({0} ∪ Set.Icc clo chi : Set ℝ), G.kappa c ≤ 1) :
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∀ δ₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ δ₂ ∈ Set.Ioo (0 : ℝ) 1, δ₁ ≤ δ₂ → ∀ c₁ c₂ : ℝ,
        (IsGreatest ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₁) c₁ →
          IsGreatest ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₂) c₂ →
          c₁ ≤ c₂) ∧
        (IsLeast ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₁) c₁ →
          IsLeast ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₂) c₂ →
          c₁ ≤ c₂) :=
  ReputationExit.RPXAux.main G hLip hdiff hvar clo chi hclo hchi hκ
