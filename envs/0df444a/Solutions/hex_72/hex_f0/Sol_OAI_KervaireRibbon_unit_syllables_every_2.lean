-- Prove2me | solution 2 for OAI.KervaireRibbon.unit_syllables_every
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-18T22:34:16.630896+00:00
-- url     : https://prove2.me/submissions/62e840ee-0a1f-4ff8-b1cc-f025d600990c

-- Generated from openai/math@1581d4c lean/OAI/GroupTheory/Kervaire/WordNormalization.lean:L56-L70
-- (upload_full_project.md Phase 4): solution for node OAI.KervaireRibbon.unit_syllables_every. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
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

-- ---- from OAI.GroupTheory.Kervaire.WordNormalization ----
namespace OAI

namespace KervaireRibbon

section
open Monoid Multiplicative
variable {A : Type*} [Group A]

lemma Normalized.one : Normalized (1 : FreeProd A) :=
  ⟨1,[],by simp [UnitSyllables],by simp [syllableEval]⟩

lemma Normalized.prependCoefficient {w : FreeProd A} (h : Normalized w) (g : A) :
    Normalized (Coprod.inl g*w) := by
  obtain ⟨a,l,hl,rfl⟩ := h
  exact ⟨g*a,l,hl,by simp only [map_mul,mul_assoc]⟩

lemma Normalized.prependLetter {w : FreeProd A} (h : Normalized w) (n : ℤ)
    (hn : n=1 ∨ n = -1) : Normalized (Coprod.inr (ofAdd n)*w) := by
  obtain ⟨a,l,hl,rfl⟩ := h
  refine ⟨1,(n,a)::l,?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hn
    · exact hl x hx
  · simp only [map_one,one_mul,syllableEval,List.map_cons,List.prod_cons,mul_assoc]

lemma Normalized.prependPower {w : FreeProd A} (h : Normalized w) (n : ℤ) :
    Normalized (Coprod.inr (ofAdd n)*w) := by
  induction n using Int.induction_on with
  | zero => simpa using h
  | succ n ih =>
    have hh := ih.prependLetter 1 (Or.inl rfl)
    convert hh using 1
    rw [add_comm,ofAdd_add,map_mul,mul_assoc]
  | pred n ih =>
    have hh := ih.prependLetter (-1) (Or.inr rfl)
    convert hh using 1
    rw [sub_eq_add_neg,add_comm,ofAdd_add,map_mul,mul_assoc]

lemma normalized_every (w : FreeProd A) : Normalized w := by
  induction w using Coprod.induction_on' with
  | one => exact Normalized.one
  | inl_mul g w ih => exact ih.prependCoefficient g
  | inr_mul n w ih => exact ih.prependPower (toAdd n)

/-- Inserting the actually trivial pair t·t⁻¹ absorbs the leading coefficient.
This is equality in the unchanged free product, not a new group relation. -/
lemma unit_syllables_every (w : FreeProd A) :
    ∃ l : List (ℤ × A), 2 ≤ l.length ∧ UnitSyllables l ∧ syllableEval l = w := by
  obtain ⟨g,l,hl,rfl⟩ := normalized_every w
  refine ⟨(1,1)::(-1,g)::l,by simp,?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl rfl
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr rfl
      · exact hl x hx
  · simp only [syllableEval,List.map_cons,List.prod_cons,map_one,mul_one,
      ofAdd_neg,map_inv]
    group

end

open Equiv Equiv.Perm
open scoped Classical
variable {I : Type*} [DecidableEq I]

end KervaireRibbon

end OAI

-- ---- platform node ----
open OAI OAI.KervaireRibbon
open Monoid Multiplicative


theorem solution : type_of% @_root_.OAI.KervaireRibbon.unit_syllables_every := @_root_.OAI.KervaireRibbon.unit_syllables_every
