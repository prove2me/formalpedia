-- Prove2me | solution 1 for DivQuotient.ec1_bcd
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T02:27:18.112733+00:00
-- url     : https://prove2.me/submissions/29bb29cf-e5f4-4c83-8a6a-da179156c86a

import Mathlib
import Definitions.hex_fe.hex_ad.Def_DivQuotient_ProofObjects

open MeasureTheory
open DivQuotient

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsMCP φ) (D : (Fin n → Lp ℝ ⊤ P) → EReal)
    (hNonneg : AxNonneg D) (hLI : AxLI D) (hSI : AxSI D) (hR : AxR φ D) (hN : AxN φ D)
    (hC : AxCLsc φ D) :
    (∀ (l : ℝ) (X : Lp ℝ ⊤ P), 0 < l → Rmap φ D (l • X) = Rmap φ D X) ∧
      (∀ X Y : Lp ℝ ⊤ P, X ≤ Y → Rmap φ D X ≤ Rmap φ D Y) ∧
      Rmap φ D 0 = 0 := by
  have zeroφ : φ 0 = 0 := by
    have h := hφ.2.2 2 0 (by norm_num)
    rw [smul_zero] at h
    linarith
  have scale (l : ℝ) (hl : 0 < l) (W : Fin n → Lp ℝ ⊤ P) :
      S (phiCenter φ (l • W)) = l • S (phiCenter φ W) := by
    unfold S
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [phiCenter, Pi.smul_apply, hφ.2.2 l _ hl, smul_sub]
    rfl
  have shrink (l : ℝ) (hl : 0 < l) (X : Lp ℝ ⊤ P) :
      Rmap φ D (l • X) ≤ Rmap φ D X := by
    unfold Rmap
    refine le_iInf₂ fun W h => ?_
    have h' : l • X ≤ S (phiCenter φ (l • W)) := by
      rw [scale l hl]
      apply (Lp.coeFn_le _ _).mp
      filter_upwards [(Lp.coeFn_le _ _).mpr h, Lp.coeFn_smul l X,
        Lp.coeFn_smul l (S (phiCenter φ W))] with x hx h1 h2
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hx hl.le
    exact (iInf₂_le (l • W) h').trans_eq (hSI l W hl)
  refine ⟨?_, ?_, ?_⟩
  · intro l X hl
    refine le_antisymm (shrink l hl X) ?_
    simpa [smul_smul, ne_of_gt hl] using shrink l⁻¹ (inv_pos.mpr hl) (l • X)
  · intro X Y h
    unfold Rmap
    exact le_iInf₂ (fun W hW => iInf₂_le W (h.trans hW))
  · unfold Rmap
    refine le_antisymm ((iInf₂_le (0 : Fin n → Lp ℝ ⊤ P) ?_).trans_eq hN.1) (le_iInf₂ (fun W _ => hNonneg W))
    simp [S, phiCenter, zeroφ]
