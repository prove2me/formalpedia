-- Prove2me | solution 1 for OAI.KervaireRibbon.unit_syllables_every
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T19:39:59.340751+00:00
-- url     : https://prove2.me/submissions/93a303f1-e88c-436a-b1c2-c6641fa729e9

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
import Definitions.hex_42.hex_99.Def_OAI_GroupTheory_Kervaire_RelatorRigidity
import Definitions.hex_1d.hex_9a.Def_OAI_GroupTheory_Kervaire_VertexJoin
import Definitions.hex_34.hex_76.Def_OAI_GroupTheory_Kervaire_Circles
import Definitions.hex_4f.hex_79.Def_OAI_GroupTheory_Kervaire_Splicing
import Definitions.hex_15.hex_ff.Def_OAI_GroupTheory_Kervaire_Capping
import Definitions.hex_00.hex_85.Def_OAI_GroupTheory_Kervaire_OuterRibbon
import Definitions.hex_1d.hex_06.Def_OAI_GroupTheory_Kervaire_RibbonProducts
import Definitions.hex_9c.hex_98.Def_OAI_GroupTheory_Kervaire_Conjugation
import Definitions.hex_ce.hex_55.Def_OAI_GroupTheory_Kervaire_Inversion
import Definitions.hex_5c.hex_88.Def_OAI_GroupTheory_Kervaire_Realization
import Definitions.hex_95.hex_a9.Def_OAI_GroupTheory_Kervaire_Annulus
import Definitions.hex_2d.hex_da.Def_OAI_GroupTheory_Kervaire_WordNormalization

open OAI OAI.KervaireRibbon
open Monoid Multiplicative
variable {A : Type*} [Group A]


theorem solution (w : FreeProd A) :
    ∃ l : List (ℤ × A), 2 ≤ l.length ∧ UnitSyllables l ∧ syllableEval l = w := by
  have hmul : ∀ l m : List (ℤ × A), syllableEval (l ++ m) = syllableEval l * syllableEval m := by
    intro l m; simp [syllableEval]
  have hU : ∀ l m : List (ℤ × A), UnitSyllables l → UnitSyllables m → UnitSyllables (l ++ m) := by
    intro l m hl hm x hx
    rcases List.mem_append.mp hx with h | h
    · exact hl x h
    · exact hm x h
  have hP : ∀ w : FreeProd A, ∃ l : List (ℤ × A), UnitSyllables l ∧ syllableEval l = w := by
    intro w
    induction w using Monoid.Coprod.induction_on with
    | inl g =>
      refine ⟨[(1, 1), (-1, g)], ?_, ?_⟩
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp
      · simp only [syllableEval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, map_one, mul_one, ← map_mul]
        rw [← mul_assoc, ← map_mul, ← ofAdd_add]; simp
    | inr n =>
      obtain ⟨k, rfl⟩ : ∃ k : ℤ, ofAdd k = n := ⟨n.toAdd, rfl⟩
      have h1 : ∃ l : List (ℤ × A), UnitSyllables l ∧ syllableEval l = Coprod.inr (ofAdd (1:ℤ)) :=
        ⟨[(1,1)], by intro x hx; simp at hx; simp [hx], by simp [syllableEval]⟩
      have h2 : ∃ l : List (ℤ × A), UnitSyllables l ∧ syllableEval l = Coprod.inr (ofAdd (-1:ℤ)) :=
        ⟨[(-1,1)], by intro x hx; simp at hx; simp [hx], by simp [syllableEval]⟩
      induction k using Int.induction_on with
      | zero => exact ⟨[], by intro x hx; simp at hx, by simp [syllableEval]⟩
      | succ k ih =>
        obtain ⟨l, hl, he⟩ := ih
        obtain ⟨m, hm, hme⟩ := h1
        exact ⟨l ++ m, hU l m hl hm, by rw [hmul, he, hme, ← map_mul, ← ofAdd_add]⟩
      | pred k ih =>
        obtain ⟨l, hl, he⟩ := ih
        obtain ⟨m, hm, hme⟩ := h2
        exact ⟨l ++ m, hU l m hl hm, by rw [hmul, he, hme, ← map_mul, ← ofAdd_add]; rfl⟩
    | mul x y hx hy =>
      obtain ⟨l, hl, he⟩ := hx
      obtain ⟨m, hm, hme⟩ := hy
      exact ⟨l ++ m, hU l m hl hm, by rw [hmul, he, hme]⟩
  obtain ⟨l, hl, he⟩ := hP w
  refine ⟨[(1, 1), (-1, 1)] ++ l, by simp, hU _ _ ?_ hl, ?_⟩
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp
  · rw [hmul, he]
    simp only [syllableEval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, map_one, mul_one]
    rw [← map_mul, ← ofAdd_add]; simp

