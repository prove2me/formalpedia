-- Prove2me | solution 1 for LangTrotter.hasse_bound
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:53:27.730782+00:00
-- url     : https://prove2.me/submissions/d971b880-99af-40c8-b82f-7fe15c16bcc3

import Theorems.hex_fc.hex_37.Thm_PolyTimeFactorization_hasse_bound
import Mathlib

namespace ShortModel

def discriminant (A B : ℤ) : ℤ := -16 * (4 * A ^ 3 + 27 * B ^ 2)

noncomputable def pointCount (A B : ℤ) (p : ℕ) : ℕ :=
  1 + Nat.card {xy : ZMod p × ZMod p //
    xy.2 ^ 2 = xy.1 ^ 3 + (A : ZMod p) * xy.1 + (B : ZMod p)}

noncomputable def trace (A B : ℤ) (p : ℕ) : ℤ :=
  (p : ℤ) + 1 - (pointCount A B p : ℤ)

def ModelGood (A B : ℤ) (p : ℕ) : Prop :=
  Nat.Prime p ∧ ¬ (p : ℤ) ∣ discriminant A B

end ShortModel

open ShortModel

theorem solution (A B : ℤ) (p : ℕ) (hp : ModelGood A B p) :
    |(trace A B p : ℝ)| ≤ 2 * Real.sqrt (p : ℝ) := by
  let _ : Fact p.Prime := ⟨hp.1⟩
  let W : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, (A : ZMod p), (B : ZMod p)⟩
  have hdisc : W.Δ = ((discriminant A B : ℤ) : ZMod p) := by
    simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, discriminant]
    ring
  have hn : W.Δ ≠ 0 := fun h => hp.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hdisc ▸ h))
  have he (xy : ZMod p × ZMod p) :
      W.toAffine.Equation xy.1 xy.2 ↔ xy.2 ^ 2 = xy.1 ^ 3 + (A : ZMod p) * xy.1 + B := by
    simp [WeierstrassCurve.Affine.equation_iff, W]
  have hc : Nat.card {xy : ZMod p × ZMod p // W.toAffine.Equation xy.1 xy.2} =
      Nat.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + (A : ZMod p) * xy.1 + B} :=
    Nat.card_congr (Equiv.subtypeEquivRight he)
  have hb := PolyTimeFactorization.hasse_bound p W hn
  rw [hc, ← abs_neg] at hb
  unfold trace pointCount
  push_cast
  convert hb using 2; ring
