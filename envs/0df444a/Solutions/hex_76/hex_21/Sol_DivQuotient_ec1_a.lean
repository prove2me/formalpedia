-- Prove2me | solution 1 for DivQuotient.ec1_a
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T02:27:11.2062+00:00
-- url     : https://prove2.me/submissions/523b35bc-dfb8-4dfe-b4de-6c3480382dd5

import Mathlib
import Definitions.hex_fe.hex_ad.Def_DivQuotient_ProofObjects

open MeasureTheory
open DivQuotient

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsMCP φ) (D : (Fin n → Lp ℝ ⊤ P) → EReal)
    (hNonneg : AxNonneg D) (hLI : AxLI D) (hSI : AxSI D) (hR : AxR φ D) (hN : AxN φ D)
    (hC : AxCLsc φ D) :
    (∀ X Y : Fin n → Lp ℝ ⊤ P, S (phiCenter φ X) = S (phiCenter φ Y) → D X = D Y) ∧
      ∀ X : Fin n → Lp ℝ ⊤ P, Rmap φ D (S (phiCenter φ X)) = D X := by
  have hc (Z : Lp ℝ ⊤ P) : φ (Z - Lp.const ⊤ P (φ Z)) = 0 := by
    simpa [sub_eq_add_neg] using hφ.2.1 Z (-φ Z)
  have hD (X : Fin n → Lp ℝ ⊤ P) : D (phiCenter φ X) = D X := by
    unfold phiCenter
    simpa only [sub_eq_add_neg, map_neg] using hLI X (fun i => -φ (X i))
  have cmp (X Y : Fin n → Lp ℝ ⊤ P) (h : S (phiCenter φ X) ≤ S (phiCenter φ Y)) : D X ≤ D Y := by
    rw [← hD X, ← hD Y]
    exact hR _ _ (fun i => (hc _).trans (hc _).symm) h
  refine ⟨fun X Y h => le_antisymm (cmp X Y h.le) (cmp Y X h.ge), ?_⟩
  intro X
  unfold Rmap
  exact le_antisymm (by apply iInf₂_le X; exact le_rfl) (le_iInf₂ (fun Y h => cmp X Y h))
