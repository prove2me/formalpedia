-- Prove2me | solution 1 for OAI.TriangularHilbert.Heat.finite_cost_dissipation
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T03:35:04.512647+00:00
-- url     : https://prove2.me/submissions/fae180e7-6c7c-4f9b-8ad1-f96e6de74715

import Mathlib
import Definitions.hex_7e.hex_52.Def_TriangularHilbert
import Definitions.hex_a9.hex_bb.Def_OAI_Analysis_TriangularHilbert_Gaussian
import Definitions.hex_3c.hex_48.Def_OAI_Analysis_TriangularHilbert_MeshMass
import Definitions.hex_d6.hex_ef.Def_OAI_Analysis_TriangularHilbert_GaussianMoments
import Definitions.hex_36.hex_9d.Def_OAI_Analysis_TriangularHilbert_SignedWindowScalar
import Definitions.hex_4d.hex_c5.Def_OAI_Analysis_TriangularHilbert_MatrixSupport
import Definitions.hex_11.hex_d8.Def_OAI_Analysis_TriangularHilbert_Support
import Definitions.hex_91.hex_b7.Def_OAI_Analysis_TriangularHilbert_WeightedGram
import Definitions.hex_ee.hex_c8.Def_OAI_Analysis_TriangularHilbert_WeightedStar
import Definitions.hex_0e.hex_86.Def_OAI_Analysis_TriangularHilbert_GroupedGaussian
import Definitions.hex_e8.hex_ac.Def_OAI_Analysis_TriangularHilbert_HeatStar
import Definitions.hex_fc.hex_f4.Def_OAI_Analysis_TriangularHilbert_HeatCost
import Definitions.hex_50.hex_0a.Def_OAI_Analysis_TriangularHilbert_NormBounds
import Definitions.hex_fa.hex_50.Def_OAI_Analysis_TriangularHilbert_HeatInsert
import Definitions.hex_fc.hex_fc.Def_OAI_Analysis_TriangularHilbert_GaussianDom
import Definitions.hex_ab.hex_d4.Def_OAI_Analysis_TriangularHilbert_PlaneChart
import Definitions.hex_8d.hex_19.Def_OAI_Analysis_TriangularHilbert_PlaneDom
import Definitions.hex_a0.hex_04.Def_OAI_Analysis_TriangularHilbert_HeatBound
import Definitions.hex_19.hex_7b.Def_OAI_Analysis_TriangularHilbert_GramDeriv
import Definitions.hex_c4.hex_6a.Def_OAI_Analysis_TriangularHilbert_PlaneIntegral

open OAI OAI.TriangularHilbert OAI.TriangularHilbert.Heat
open MatrixEnergy
open scoped BigOperators


theorem solution (α : Three → ℝ) (hα : ∀ w, 0 ≤ α w)
    (K : Three → Three → ℝ) (Z : Three → ℝ) (hK : ∀ v w, 0 ≤ K v w)
    (hrow : ∀ v, 2*Z v ≤ ∑ w, if w = v then 0 else K v w)
    (hcol : ∀ w, (∑ v, if v = w then 0 else K v w) ≤ Real.sqrt 2 * K w w) :
    (∑ v, ((∑ w, α w)*Z v - (∑ w, α w*K v w))) ≤
      ∑ w, (-α w + Real.sqrt 2 * max 0 ((∑ v, α v)/2-α w))*K w w := by
  set S := ∑ w, α w with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg (fun w _ => hα w)
  have key : ∀ w, (S/2 - α w) * (∑ v, if v = w then 0 else K v w) ≤ (Real.sqrt 2 * max 0 (S/2-α w)) * K w w := by
    intro w
    have hC : 0 ≤ ∑ v, if v = w then 0 else K v w :=
      Finset.sum_nonneg (fun v _ => by split_ifs <;> simp [hK])
    calc (S/2 - α w) * (∑ v, if v = w then 0 else K v w)
        ≤ max 0 (S/2-α w) * (∑ v, if v = w then 0 else K v w) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hC
      _ ≤ max 0 (S/2-α w) * (Real.sqrt 2 * K w w) :=
          mul_le_mul_of_nonneg_left (hcol w) (le_max_left _ _)
      _ = _ := by ring
  have hr : ∀ v, S * Z v ≤ S/2 * ∑ w, if w = v then 0 else K v w := by
    intro v; nlinarith [hrow v]
  have k0 := key 0; have k1 := key 1; have k2 := key 2
  have r0 := hr 0; have r1 := hr 1; have r2 := hr 2
  simp only [Fin.sum_univ_three, Fin.isValue] at k0 k1 k2 r0 r1 r2 hSdef ⊢
  simp at k0 k1 k2 r0 r1 r2
  clear_value S
  linarith

