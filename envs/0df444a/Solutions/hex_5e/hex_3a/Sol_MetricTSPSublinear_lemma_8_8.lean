-- Prove2me | solution 1 for MetricTSPSublinear.lemma_8_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:16:25.765588+00:00
-- url     : https://prove2.me/submissions/4bcd8648-946e-4445-9206-3e6456cd86a5

import Mathlib
import Definitions.hex_79.hex_dc.Def_MTSPR_MATH2

open scoped Classical

theorem solution {N : ℕ} (L : ℕ) (b hw : Fin (N + 1) → ℝ) (g₁ g₂ : ℕ)
    (par : Fin (N + 1) → Fin (N + 1)) (hpar : ∀ x, x ≠ 0 → par x < x)
    (hb0 : ∀ z, 0 ≤ b z) (hw0 : ∀ z, 0 ≤ hw z) (hL : L ≤ N)
    (hspine : ∀ z : Fin (N + 1), z ≠ 0 → z.val ≤ L → (par z).val + 1 = z.val)
    {n m : ℕ} (d : Fin n → Fin n → ℝ) (K : TreeCoverLB.WeightedTree (Fin m)) (q : Fin n → Fin m)
    {ι : Type} (cellNodes : ι → Finset (Fin m)) (cell : Fin n → ι) (P : ι) (p₁ p₂ : Fin m)
    (hp₁ : MTSPGL.IsPort cellNodes P p₁) (hp₂ : MTSPGL.IsPort cellNodes P p₂) (hp₁₂ : p₁ ≠ p₂)
    (hports : ∀ p, MTSPGL.IsPort cellNodes P p → p = p₁ ∨ p = p₂)
    (a : Fin (N + 1) → ℝ) (hba : ∀ z, b z ≤ a z) (r : ℝ) (hr : 0 ≤ r) (hg₁ : g₁ ≤ L) (hg₂ : g₂ ≤ L)
    (hlen₁ : MTSPRC.ps a g₁ ≤ 6 * r) (hlen₂ : MTSPRC.ps a L - MTSPRC.ps a g₂ ≤ 6 * r)
    (hund₁ : 3 * r ≤ MTSPRC.ps b g₁) (hund₂ : 3 * r ≤ MTSPRC.ps b L - MTSPRC.ps b g₂)
    (ev : Fin n → Fin (N + 1)) (pos : Fin n → ℕ)
    (hK₁ : ∀ v, cell v = P → K.dist (q v) p₁ = MTSPRC.ps a (pos v))
    (hK₂ : ∀ v, cell v = P → K.dist (q v) p₂ = MTSPRC.ps a L - MTSPRC.ps a (pos v))
    (hK₁₂ : K.dist p₁ p₂ = MTSPRC.ps a L)
    (hpos : ∀ v, cell v = P → pos v ≤ L)
    (halign : ∀ v, cell v = P →
      |MTSPRC.ps b (MTSPRC.foot par hpar L (ev v)).val - MTSPRC.ps b (pos v)| ≤ r)
    (hdepth : ∀ v, cell v = P → MTSPRC.depth par hpar L hw (ev v) ≤ r)
    (hguard : ∀ v, cell v = P → (MTSPRC.ps a (pos v) ≤ 6 * r ∨ MTSPRC.ps a L - MTSPRC.ps a (pos v) ≤ 6 * r) →
      MTSPRC.depth par hpar L hw (ev v) = 0)
    (hdom : ∀ u v, cell u = P → cell v = P →
      ∑ z ∈ symmDiff (MTSPRC.hang par hpar L (ev u)) (MTSPRC.hang par hpar L (ev v)), hw z +
        |MTSPRC.ps b (MTSPRC.foot par hpar L (ev u)).val - MTSPRC.ps b (MTSPRC.foot par hpar L (ev v)).val| ≤ d u v)
    (hleafH : ∀ x : Fin (N + 1), L < x.val → (∀ z, z ≠ 0 → par z ≠ x) → ∃ v, cell v = P ∧ ev v = x) :
    MTSPRC.Feasible d K q cellNodes cell P (MTSPRC.regTree L b hw g₁ g₂ par hpar hb0 hw0) ev
        (fun p => if p = p₁ then 0 else MTSPRC.lnode hL) ∧
    MTSPRC.ps b L - 12 * r + ∑ z ∈ Finset.univ.filter (fun z : Fin (N + 1) => L < z.val), hw z ≤
      ∑ e ∈ (MTSPRC.regTree L b hw g₁ g₂ par hpar hb0 hw0).G.edgeFinset,
        (MTSPRC.regTree L b hw g₁ g₂ par hpar hb0 hw0).w e ∧
    ∀ KP : ℝ, (∀ (k : ℕ) (t : TreeCoverLB.WeightedTree (Fin k)) (ev : Fin n → Fin k) (ep : Fin m → Fin k),
      MTSPRC.Feasible d K q cellNodes cell P t ev ep → ∑ e ∈ t.G.edgeFinset, t.w e ≤ KP) →
      MTSPRC.ps b L - 12 * r + ∑ z ∈ Finset.univ.filter (fun z : Fin (N + 1) => L < z.val), hw z ≤ KP :=
  MTSPRC.lemma_8_8 L b hw g₁ g₂ par hpar hb0 hw0 hL hspine d K q cellNodes cell P p₁ p₂ hp₁ hp₂ hp₁₂ hports
    a hba r hr hg₁ hg₂ hlen₁ hlen₂ hund₁ hund₂ ev pos hK₁ hK₂ hK₁₂ hpos halign hdepth hguard hdom hleafH
