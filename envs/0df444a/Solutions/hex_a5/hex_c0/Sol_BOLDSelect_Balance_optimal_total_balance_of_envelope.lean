-- Prove2me | solution 1 for BOLDSelect.Balance.optimal_total_balance_of_envelope
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T13:26:08.698609+00:00
-- url     : https://prove2.me/submissions/e32e60ee-350e-4ffa-a88a-d6bf04dbd475

import Theorems.hex_68.hex_d4.Thm_BOLDSelect_Balance_envelope_hasFDerivAt
import Theorems.hex_32.hex_a0.Thm_BOLDSelect_Balance_optimal_total_balance_of_hasFDerivAt

open Filter Topology Finset

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (xstar : Fin M)
    (G : Fin M → ℝ → ℝ → ℝ) (I : Fin M → ℝ → ℝ) (U : Fin M → ℝ × ℝ → ℝ) (α : Fin M → ℝ)
    (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1) (hM : ∃ x, x ≠ xstar)
    (hle : ∀ x, x ≠ xstar → ∀ᶠ z in 𝓝 (α xstar, α x),
      ∀ u, G x z.1 z.2 ≤ z.1 * I xstar u + z.2 * I x u)
    (hle₀ : ∀ x, x ≠ xstar → ∀ u, G x (α xstar) (α x) ≤ α xstar * I xstar u + α x * I x u)
    (heq : ∀ x, x ≠ xstar → ∀ᶠ z in 𝓝 (α xstar, α x),
      G x z.1 z.2 = z.1 * I xstar (U x z) + z.2 * I x (U x z))
    (heq₀ : ∀ x, x ≠ xstar → G x (α xstar) (α x) =
      α xstar * I xstar (U x (α xstar, α x)) + α x * I x (U x (α xstar, α x)))
    (hcont₁ : ∀ x, x ≠ xstar → Tendsto (fun z => I xstar (U x z)) (𝓝 (α xstar, α x))
      (𝓝 (I xstar (U x (α xstar, α x)))))
    (hcont₂ : ∀ x, x ≠ xstar → Tendsto (fun z => I x (U x z)) (𝓝 (α xstar, α x))
      (𝓝 (I x (U x (α xstar, α x)))))
    (hpos : ∀ x, x ≠ xstar → 0 < I x (U x (α xstar, α x)))
    (hopt : ∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 →
      ∃ y, y ≠ xstar ∧ ∀ x, x ≠ xstar → G y (β xstar) (β y) ≤ G x (α xstar) (α x)) :
    ∑ x ∈ univ.erase xstar, I xstar (U x (α xstar, α x)) / I x (U x (α xstar, α x)) = 1 := by
  have hD : ∀ x, x ≠ xstar → HasFDerivAt (fun γ : Fin M → ℝ => G x (γ xstar) (γ x))
      (I xstar (U x (α xstar, α x)) • ContinuousLinearMap.proj xstar +
        I x (U x (α xstar, α x)) • ContinuousLinearMap.proj x : (Fin M → ℝ) →L[ℝ] ℝ) α := by
    intro x hx
    have hE := envelope_hasFDerivAt (fun z => G x z.1 z.2) (I xstar) (I x) (U x)
      (α xstar, α x) (hle x hx) (hle₀ x hx) (heq x hx) (heq₀ x hx) (hcont₁ x hx) (hcont₂ x hx)
    set π : (Fin M → ℝ) →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.proj xstar).prod (ContinuousLinearMap.proj x) with hπ
    have hc := hE.comp α π.hasFDerivAt
    refine hc.congr_fderiv ?_
    ext γ
    simp [hπ]
  exact optimal_total_balance_of_hasFDerivAt (fun β x => G x (β xstar) (β x)) xstar α hα hα1
    (fun x => I xstar (U x (α xstar, α x))) (fun x => I x (U x (α xstar, α x))) hpos hD hopt


