-- Prove2me | solution 1 for OAI.KervaireRibbon.chain_cap
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T19:37:37.784496+00:00
-- url     : https://prove2.me/submissions/fab3747b-9f52-4f8f-8f8f-2eabb6ebe446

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

open OAI OAI.KervaireRibbon
open Equiv Equiv.Perm
open scoped Classical
variable {D : Type*} [DecidableEq D] [Finite D]


omit [Finite D] in
theorem solution (σ : Perm D) (pre post : List D) {d x y : D}
    (hc : (pre ++ d::x::y::post).IsChain (fun x y ↦ σ x = y))
    (hxy : x ≠ y) (hno : ∀ z ∈ pre ++ d::post, z ≠ x ∧ z ≠ y) :
    (pre ++ d::post).IsChain (fun a b ↦ erase (erase σ x) y a = b) := by
  have key : ∀ a b, a ≠ x → a ≠ y → b ≠ x → b ≠ y → σ a = b → erase (erase σ x) y a = b := by
    intro a b ha1 ha2 hb1 hb2 hab
    have h1 : erase σ x a = b := by rw [erase_apply σ x a ha1, if_neg (by rw [hab]; exact hb1), hab]
    rw [erase_apply _ y a ha2, if_neg (by rw [h1]; exact hb2), h1]
  rw [List.isChain_split] at hc ⊢
  obtain ⟨hc1, hc2⟩ := hc
  constructor
  · refine hc1.imp_of_mem_imp ?_
    intro a b ha hb hab
    have ha' : a ∈ pre ++ d :: post := by simp at ha ⊢; tauto
    have hb' : b ∈ pre ++ d :: post := by simp at hb ⊢; tauto
    exact key a b (hno a ha').1 (hno a ha').2 (hno b hb').1 (hno b hb').2 hab
  · have hd := hno d (by simp)
    rw [List.isChain_cons_cons, List.isChain_cons_cons] at hc2
    obtain ⟨hdx, hxy', hc3⟩ := hc2
    cases post with
    | nil => exact List.IsChain.singleton _
    | cons p post' =>
      rw [List.isChain_cons_cons] at hc3 ⊢
      have hp := hno p (by simp)
      refine ⟨?_, hc3.2.imp_of_mem_imp ?_⟩
      · have h1 : erase σ x d = y := by rw [erase_apply σ x d hd.1, if_pos hdx, hxy']
        rw [erase_apply _ y d hd.2, if_pos h1, erase_apply σ x y (Ne.symm hxy), if_neg (by rw [hc3.1]; exact hp.1), hc3.1]
      · intro a b ha hb hab
        have ha' := hno a (by simp at ha ⊢; tauto)
        have hb' := hno b (by simp at hb ⊢; tauto)
        exact key a b ha'.1 ha'.2 hb'.1 hb'.2 hab

