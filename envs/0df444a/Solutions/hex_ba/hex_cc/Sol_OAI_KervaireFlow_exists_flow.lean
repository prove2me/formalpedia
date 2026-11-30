-- Prove2me | solution 1 for OAI.KervaireFlow.exists_flow
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T19:47:42.132257+00:00
-- url     : https://prove2.me/submissions/6c6a5616-3249-41ef-af01-319b924ae1e5

import Mathlib
import Definitions.hex_99.hex_e0.Def_Kervaire
import Definitions.hex_0f.hex_79.Def_OAI_GroupTheory_Kervaire_Reductions
import Definitions.hex_ba.hex_3e.Def_OAI_GroupTheory_Kervaire_PermutationCycles
import Definitions.hex_f1.hex_d5.Def_OAI_GroupTheory_Kervaire_Components
import Definitions.hex_ae.hex_92.Def_OAI_GroupTheory_Kervaire_Suppression
import Definitions.hex_9c.hex_f3.Def_OAI_GroupTheory_Kervaire_ComponentFibers
import Definitions.hex_37.hex_a0.Def_OAI_GroupTheory_Kervaire_StrongLimits
import Definitions.hex_a0.hex_98.Def_OAI_GroupTheory_Kervaire_SpectralMeasures
import Definitions.hex_ea.hex_34.Def_OAI_GroupTheory_Kervaire_SpectralLogarithm
import Definitions.hex_40.hex_aa.Def_OAI_GroupTheory_Kervaire_ScalarPhase
import Definitions.hex_83.hex_eb.Def_OAI_GroupTheory_Kervaire_TraceCalculus
import Definitions.hex_a5.hex_bd.Def_OAI_GroupTheory_Kervaire_SpectralApproximation
import Definitions.hex_e8.hex_5f.Def_OAI_GroupTheory_Kervaire_PhaseSubadditivity
import Definitions.hex_f8.hex_a0.Def_OAI_GroupTheory_Kervaire_PhaseNaturality
import Definitions.hex_3f.hex_e9.Def_OAI_GroupTheory_Kervaire_PhaseGrids
import Definitions.hex_89.hex_08.Def_OAI_GroupTheory_Kervaire_RegularOperators
import Definitions.hex_91.hex_da.Def_OAI_GroupTheory_Kervaire_MatrixTrace
import Definitions.hex_7b.hex_3a.Def_OAI_GroupTheory_Kervaire_MatrixShifts
import Definitions.hex_c0.hex_74.Def_OAI_GroupTheory_Kervaire_WeightedCycles
import Definitions.hex_51.hex_e5.Def_OAI_GroupTheory_Kervaire_PhaseFaithfulness
import Definitions.hex_16.hex_e5.Def_OAI_GroupTheory_Kervaire_PhaseDimension
import Definitions.hex_2e.hex_80.Def_OAI_GroupTheory_Kervaire_MixingOperators
import Definitions.hex_2b.hex_d8.Def_OAI_GroupTheory_Kervaire_HaarCurrents
import Definitions.hex_1a.hex_d8.Def_OAI_GroupTheory_Kervaire_CurrentPullback
import Definitions.hex_9d.hex_75.Def_OAI_GroupTheory_Kervaire_IncidenceSpaces
import Definitions.hex_d1.hex_23.Def_OAI_GroupTheory_Kervaire_IncidenceTangent
import Definitions.hex_c5.hex_1a.Def_OAI_GroupTheory_Kervaire_UnitaryHomotopy
import Definitions.hex_b3.hex_c0.Def_OAI_GroupTheory_Kervaire_IncidenceDegree
import Definitions.hex_d7.hex_21.Def_OAI_GroupTheory_Kervaire_CurrentExistence
import Definitions.hex_58.hex_ef.Def_OAI_GroupTheory_Kervaire_SignedIncidence
import Definitions.hex_ce.hex_1b.Def_OAI_GroupTheory_Kervaire_FixedSpaces
import Definitions.hex_09.hex_72.Def_OAI_GroupTheory_Kervaire_Traversal
import Definitions.hex_07.hex_1b.Def_OAI_GroupTheory_Kervaire_BoundaryFlow

open OAI OAI.KervaireFlow
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff
open MeasureTheory NormedSpace
open scoped ContDiff
open Module Set ContinuousAlternatingMap
open Matrix Module
open scoped ContDiff Matrix.Norms.L2Operator
open scoped ComplexOrder
open scoped ContDiff
open NormedSpace Complex
open scoped ContDiff Matrix.Norms.L2Operator
open MeasureTheory Set Filter
open scoped Topology ContDiff
open Matrix
open scoped Classical
variable {D Z : Type*} [Fintype D] [Fintype Z]


theorem solution (b : D → Z) (θ : Equiv.Perm D) (hθ : ∀ d, θ (θ d) = d)
    (hconn : ∀ x y, Relation.ReflTransGen (Adj b θ) x y)
    (root : Z) (η : Z → ℝ) (hη : ∑ z, η z = 0) :
    ∃ γ : D → ℝ, (∀ d, γ (θ d) = -γ d) ∧
      ∀ z, (∑ d, if b d = z then γ d else 0) = η z := by
  let δ : Z → Z → ℝ := fun x z => if x = z then 1 else 0
  have hstep : ∀ x y, Relation.ReflTransGen (Adj b θ) x y →
      ∃ γ : D → ℝ, (∀ d, γ (θ d) = -γ d) ∧ ∀ z, (∑ d, if b d = z then γ d else 0) = δ x z - δ y z := by
    intro x y h
    induction h with
    | refl => exact ⟨0, by simp, by intro z; simp⟩
    | tail _ hyw ih =>
      rename_i y w
      obtain ⟨γ, hγ1, hγ2⟩ := ih
      obtain ⟨d, rfl, rfl⟩ := hyw
      refine ⟨fun e => γ e + ((if e = d then 1 else 0) - (if e = θ d then 1 else 0)), ?_, ?_⟩
      · intro e
        dsimp only
        rw [hγ1]
        have h1 : (θ e = d) ↔ (e = θ d) := ⟨fun h => by rw [← h, hθ], fun h => by rw [h, hθ]⟩
        have h2 : (θ e = θ d) ↔ (e = d) := θ.injective.eq_iff
        simp only [h1, h2]; ring
      · intro z
        have hs : ∀ e, (if b e = z then γ e + ((if e = d then (1:ℝ) else 0) - (if e = θ d then 1 else 0)) else 0)
            = (if b e = z then γ e else 0) + ((if e = d then (if b d = z then 1 else 0) else 0)
              - (if e = θ d then (if b (θ d) = z then 1 else 0) else 0)) := by
          intro e
          by_cases h1 : e = d
          · rw [h1]
            by_cases h2 : d = θ d
            · have h3 : θ d = d := h2.symm
              simp only [h3, if_true]; split_ifs <;> ring
            · simp only [h2, if_true, if_false]; split_ifs <;> ring
          · by_cases h2 : e = θ d
            · rw [h2]; have h3 : θ d ≠ d := fun h => h1 (h2.trans h)
              simp only [h3, if_true, if_false]; split_ifs <;> ring
            · simp only [h1, h2, if_false]; split_ifs <;> ring
        simp only [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, hγ2]
        simp only [δ]; ring
  choose γz hγz1 hγz2 using fun z => hstep z root (hconn z root)
  refine ⟨fun e => ∑ z, η z * γz z e, ?_, ?_⟩
  · intro e
    simp only [hγz1, mul_neg, Finset.sum_neg_distrib]
  · intro w
    have : ∀ d, (if b d = w then ∑ z, η z * γz z d else 0) = ∑ z, η z * (if b d = w then γz z d else 0) := by
      intro d; split_ifs <;> simp
    simp only [this]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hγz2, δ, mul_sub, Finset.sum_sub_distrib]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split_ifs <;> simp [hη]

