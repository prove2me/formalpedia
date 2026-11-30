-- Prove2me | solution 1 for MetricTSPSublinear.claim_8_15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:32:22.921048+00:00
-- url     : https://prove2.me/submissions/95926bee-8359-489c-bb1f-c4e7753e64a3

import Mathlib
import Definitions.hex_99.hex_35.Def_MTSPR_MATH3

open scoped Classical

theorem solution {n m : ℕ} (d : Fin n → Fin n → ℝ) (K : TreeCoverLB.WeightedTree (Fin m))
    (q : Fin n → Fin m) {ι : Type} (cellNodes : ι → Finset (Fin m)) (cell : Fin n → ι)
    (hconn : ∀ P, (K.G.induce (cellNodes P : Set (Fin m))).Preconnected)
    (hedge : ∀ a b, K.G.Adj a b → ∃! P, a ∈ cellNodes P ∧ b ∈ cellNodes P)
    (hcell : ∀ v, q v ∈ cellNodes (cell v))
    (hq : ∀ u v, K.dist (q u) (q v) ≤ d u v)
    {E : Finset (Sym2 (Fin n))} (hE : DoublingMST.IsMSTOf d Finset.univ E)
    (𝒮 : Finset ι) (h𝒮 : ∀ P ∈ 𝒮, ∃ v, cell v ≠ P) :
    ∑ P ∈ 𝒮, MTSPPM.mP d K q cellNodes cell P ≤ 2 * DoublingMST.treeWeight d E :=
  MTSPPM.sum_mP_le_two_mul_MST d K q cellNodes cell hconn hedge hcell hq hE 𝒮 h𝒮
