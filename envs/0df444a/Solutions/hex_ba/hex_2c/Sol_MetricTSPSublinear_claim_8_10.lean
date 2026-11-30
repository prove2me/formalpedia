-- Prove2me | solution 1 for MetricTSPSublinear.claim_8_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:11:09.982639+00:00
-- url     : https://prove2.me/submissions/3e1cb4e0-5307-4b44-966b-c87a18592de3

import Mathlib
import Definitions.hex_79.hex_dc.Def_MTSPR_MATH2

open scoped Classical

theorem solution {N : ℕ} (L : ℕ) (b hw : Fin (N + 1) → ℝ) (g₁ g₂ : ℕ)
    (par : Fin (N + 1) → Fin (N + 1)) (hpar : ∀ x, x ≠ 0 → par x < x)
    (hb0 : ∀ z, 0 ≤ b z) (hw0 : ∀ z, 0 ≤ hw z) (hL : L ≤ N)
    (hspine : ∀ z : Fin (N + 1), z ≠ 0 → z.val ≤ L → (par z).val + 1 = z.val)
    {n : ℕ} (d : Fin n → Fin n → ℝ) (a : Fin (N + 1) → ℝ) (hba : ∀ z, b z ≤ a z)
    (r : ℝ) (hr : 0 ≤ r) (hg₂ : g₂ ≤ L)
    (hund₁ : 3 * r ≤ MTSPRC.ps b g₁) (hund₂ : 3 * r ≤ MTSPRC.ps b L - MTSPRC.ps b g₂)
    (inP : Fin n → Prop) (ev : Fin n → Fin (N + 1)) (pos : Fin n → ℕ)
    (hpos : ∀ v, inP v → pos v ≤ L)
    (halign : ∀ v, inP v → |MTSPRC.ps b (MTSPRC.foot par hpar L (ev v)).val - MTSPRC.ps b (pos v)| ≤ r)
    (hdepth : ∀ v, inP v → MTSPRC.depth par hpar L hw (ev v) ≤ r)
    (hguard : ∀ v, inP v → (MTSPRC.ps a (pos v) ≤ 6 * r ∨ MTSPRC.ps a L - MTSPRC.ps a (pos v) ≤ 6 * r) →
      MTSPRC.depth par hpar L hw (ev v) = 0)
    (hdom : ∀ u v, inP u → inP v →
      ∑ z ∈ symmDiff (MTSPRC.hang par hpar L (ev u)) (MTSPRC.hang par hpar L (ev v)), hw z +
        |MTSPRC.ps b (MTSPRC.foot par hpar L (ev u)).val - MTSPRC.ps b (MTSPRC.foot par hpar L (ev v)).val| ≤ d u v)
    (hleafH : ∀ x : Fin (N + 1), L < x.val → (∀ z, z ≠ 0 → par z ≠ x) → ∃ v, inP v ∧ ev v = x) :
    (∀ u v, inP u → inP v → (MTSPRC.regTree L b hw g₁ g₂ par hpar hb0 hw0).dist (ev u) (ev v) ≤ d u v) ∧
    (∀ v, inP v → (MTSPRC.regTree L b hw g₁ g₂ par hpar hb0 hw0).dist (ev v) 0 ≤ MTSPRC.ps a (pos v)) ∧
    (∀ v, inP v → (MTSPRC.regTree L b hw g₁ g₂ par hpar hb0 hw0).dist (ev v) (MTSPRC.lnode hL) ≤
      MTSPRC.ps a L - MTSPRC.ps a (pos v)) ∧
    (MTSPRC.regTree L b hw g₁ g₂ par hpar hb0 hw0).dist 0 (MTSPRC.lnode hL) ≤ MTSPRC.ps a L ∧
    (∀ c, (∀ y₁ y₂, (MTSPRC.regTree L b hw g₁ g₂ par hpar hb0 hw0).G.Adj c y₁ →
        (MTSPRC.regTree L b hw g₁ g₂ par hpar hb0 hw0).G.Adj c y₂ → y₁ = y₂) →
      (∃ v, inP v ∧ ev v = c) ∨ c = 0 ∨ c = MTSPRC.lnode hL) :=
  MTSPRC.regTree_h9 L b hw g₁ g₂ par hpar hb0 hw0 hL hspine d a hba r hr hg₂ hund₁ hund₂ inP ev pos hpos
    halign hdepth hguard hdom hleafH
