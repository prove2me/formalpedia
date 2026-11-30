-- Prove2me | solution 1 for MetricTSPSublinear.lemma_8_5_interval
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:14:52.131225+00:00
-- url     : https://prove2.me/submissions/c2a1dc6d-98ff-4b94-b95d-3a05cf17dc77

import Mathlib
import Definitions.hex_79.hex_dc.Def_MTSPR_MATH2

open scoped Classical

theorem solution {n m : ℕ} (d : Fin n → Fin n → ℝ) (K : TreeCoverLB.WeightedTree (Fin m)) (q : Fin n → Fin m)
    {ι : Type} (cellNodes : ι → Finset (Fin m)) (cell : Fin n → ι)
    (P : ι) (p₁ p₂ : Fin m) (hI : MTSPRC.IsInterval K cellNodes P p₁ p₂)
    (hconn : (K.G.induce (cellNodes P : Set (Fin m))).Preconnected)
    (hedge : ∀ a b, K.G.Adj a b → ∃! R, a ∈ cellNodes R ∧ b ∈ cellNodes R)
    (hcell : ∀ v, q v ∈ cellNodes (cell v))
    (hleafK : ∀ c, (∀ y₁ y₂, K.G.Adj c y₁ → K.G.Adj c y₂ → y₁ = y₂) → ∃ s, q s = c)
    (hq : ∀ u v, K.dist (q u) (q v) ≤ d u v) :
    (∃ (k : ℕ) (t : TreeCoverLB.WeightedTree (Fin k)) (ev : Fin n → Fin k) (ep : Fin m → Fin k),
      MTSPRC.Feasible d K q cellNodes cell P t ev ep ∧ ∑ e ∈ t.G.edgeFinset, t.w e = K.dist p₁ p₂) ∧
    ∀ KP : ℝ, (∀ (k : ℕ) (t : TreeCoverLB.WeightedTree (Fin k)) (ev : Fin n → Fin k) (ep : Fin m → Fin k),
      MTSPRC.Feasible d K q cellNodes cell P t ev ep → ∑ e ∈ t.G.edgeFinset, t.w e ≤ KP) →
      K.dist p₁ p₂ ≤ KP :=
  MTSPRC.interval_KP_ge d K q cellNodes cell P p₁ p₂ hI hconn hedge hcell hleafK hq
