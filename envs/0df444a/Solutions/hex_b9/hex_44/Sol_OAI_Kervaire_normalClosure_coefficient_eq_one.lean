-- Prove2me | solution 1 for OAI.Kervaire.normalClosure_coefficient_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-18T22:38:13.784001+00:00
-- url     : https://prove2.me/submissions/dc529afa-4fcc-4943-a7ad-2a16086fb6fa

-- Generated from openai/math@1581d4c lean/OAI/GroupTheory/Kervaire/Main.lean:L41-L82
-- (upload_full_project.md Phase 4): solution for node OAI.Kervaire.normalClosure_coefficient_eq_one. The node keeps its source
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
import Theorems.hex_5b.hex_45.Thm_OAI_KervaireRibbon_OuterRibbon_coefficient_eq_one
import Theorems.hex_fb.hex_75.Thm_OAI_KervaireRibbon_OuterRibbon_value_base
import Theorems.hex_af.hex_0b.Thm_OAI_KervaireRibbon_circle_cycles
import Theorems.hex_66.hex_29.Thm_OAI_KervaireRibbon_circle_formPerm
import Theorems.hex_72.hex_f0.Thm_OAI_KervaireRibbon_unit_syllables_every

-- ---- from OAI.GroupTheory.Kervaire.Realization ----
namespace OAI

section
noncomputable section

namespace KervaireRibbon
open Equiv Equiv.Perm Monoid Multiplicative
open scoped Classical
variable {I : Type} {A : Type*} [Group A]

lemma Realized.coefficient_eq_one [Fintype I] [Nonempty I] {ρ : Perm I} {a : I → A} {s : I → ℤ}
    (hρ : ∀ i j, ρ.SameCycle i j) (hs : ∀ i, s i=1 ∨ s i = -1)
    (hsum : (∑ i, s i)=1 ∨ (∑ i, s i) = -1) {g : A}
    (h : Realized ρ a s (Coprod.inl g)) : g=1 := by
  obtain ⟨D,V,fd,dd,fv,o,l,r,hr⟩ := h
  exact r.coefficient_eq_one hρ hs hsum g hr
end KervaireRibbon

end
end

end OAI

-- ---- from OAI.GroupTheory.Kervaire.WordNormalization ----
namespace OAI

namespace KervaireRibbon

section
open Monoid Multiplicative
variable {A : Type*} [Group A]

lemma syllableEval_exponent (l : List (ℤ × A)) :
    toAdd (Coprod.snd (syllableEval l)) = (l.map Prod.fst).sum := by
  induction l with
  | nil => simp [syllableEval]
  | cons x l ih =>
    simp only [syllableEval,List.map_cons,List.prod_cons] at ih ⊢
    simpa using congrArg (fun n : ℤ ↦ x.1+n) ih
end

open Equiv Equiv.Perm
open scoped Classical
variable {I : Type*} [DecidableEq I]

lemma formPerm_sameCycle_all [Finite I] (i : I) (l : List I) (hn : (i::l).Nodup)
    (hcover : ∀ j, j ∈ i::l) : ∀ j k, (i::l).formPerm.SameCycle j k := by
  intro j k
  have hc := circle_formPerm i l hn
  exact ((circle_cycles _ i l hc j).mpr (hcover j)).symm.trans
    ((circle_cycles _ i l hc k).mpr (hcover k))
end KervaireRibbon

end OAI

-- ---- from OAI.GroupTheory.Kervaire.Main ----
namespace OAI

section
noncomputable section

namespace KervaireRibbon
open Equiv Equiv.Perm Monoid Multiplicative
open scoped Classical
variable {I : Type} {A : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Group A]

lemma relator_ribbon_realized (ρ : Perm I) (hρ : ∀ i j, ρ.SameCycle i j) (a : I → A)
    (s : I → ℤ) (hs : ∀ i, s i=1 ∨ s i = -1) (i : I) (l : List I)
    (hc : Circle ρ i l) (hn : (i::l).Nodup) (hcover : ∀ j, j ∈ i::l) :
    Realized ρ a s (dartEval s a (i::l)) :=
  ⟨(I⊕I)⊕PUnit,PUnit,inferInstance,inferInstance,inferInstance,Sum.inr PUnit.unit,
    (i::l).map (fun j ↦ Sum.inl (Sum.inr j)),OuterRibbon.base ρ hρ a s hs i l hc hn hcover,
    OuterRibbon.value_base ρ hρ a s hs i l hc hn hcover⟩

lemma relator_normalClosure_coefficient_eq_one (ρ : Perm I) (hρ : ∀ i j, ρ.SameCycle i j)
    (a : I → A) (s : I → ℤ) (hs : ∀ i, s i=1 ∨ s i = -1)
    (hsum : (∑ i, s i)=1 ∨ (∑ i, s i) = -1) (i : I) (l : List I)
    (hc : Circle ρ i l) (hn : (i::l).Nodup) (hcover : ∀ j, j ∈ i::l)
    (g : A) (hg : Coprod.inl g ∈ Subgroup.normalClosure ({dartEval s a (i::l)} : Set (FreeProd A))) :
    g=1 := by
  have hle : Subgroup.normalClosure ({dartEval s a (i::l)} : Set (FreeProd A)) ≤ realizedSubgroup ρ a s := by
    apply Subgroup.normalClosure_le_normal
    intro w hw
    have he : w = dartEval s a (i::l) := Set.mem_singleton_iff.mp hw
    subst w
    exact relator_ribbon_realized ρ hρ a s hs i l hc hn hcover
  exact (hle hg).coefficient_eq_one hρ hs hsum
end KervaireRibbon

namespace Kervaire
open Monoid Multiplicative Equiv
open KervaireRibbon
open scoped Classical

/-- The finite relator indices range over positions, not over the possibly
uncountable coefficient group. The original element and exponent are preserved. -/
lemma normalClosure_coefficient_eq_one {A : Type*} [Group A] (w : WordGroup A)
    (hw : Unimodular w) (g : A) (hg : Coprod.inl g ∈ relatorClosure w) : g=1 := by
  obtain ⟨l,hlen,hunit,heval⟩ := unit_syllables_every w
  let I := Fin l.length
  let s : I → ℤ := fun i ↦ (l.get i).1
  let a : I → A := fun i ↦ (l.get i).2
  let e : List I := List.finRange l.length
  have hne : e ≠ [] := by
    intro he
    have hpos : 0 < l.length := by omega
    have hm : (⟨0,hpos⟩ : I) ∈ e := List.mem_finRange _
    rw [he] at hm
    exact List.not_mem_nil hm
  obtain ⟨i,is,he⟩ := List.exists_cons_of_ne_nil hne
  have : Nonempty I := ⟨i⟩
  let ρ : Perm I := e.formPerm
  have hn : (i::is).Nodup := by rw [← he]; exact List.nodup_finRange _
  have hcover : ∀ j : I, j ∈ i::is := by intro j; rw [← he]; exact List.mem_finRange j
  have hc : Circle ρ i is := by change Circle e.formPerm i is; rw [he]; exact circle_formPerm i is hn
  have hρ : ∀ j k : I, ρ.SameCycle j k := by
    change ∀ j k, e.formPerm.SameCycle j k
    rw [he]
    exact formPerm_sameCycle_all i is hn hcover
  have hs : ∀ j : I, s j=1 ∨ s j = -1 := fun j ↦ hunit _ (List.get_mem l j)
  have heval' : dartEval s a (i::is) = w := by
    rw [← he]
    change (List.map (fun j : I ↦ Coprod.inr (ofAdd (l.get j).1)*Coprod.inl (l.get j).2) e).prod = w
    change (List.map ((fun x : ℤ×A ↦ Coprod.inr (ofAdd x.1)*Coprod.inl x.2) ∘ l.get) e).prod = w
    rw [← List.map_map (f := l.get) (g := fun x : ℤ×A ↦ Coprod.inr (ofAdd x.1)*Coprod.inl x.2)]
    rw [← List.ofFn_eq_map,List.ofFn_get]
    exact heval
  have hsumEq : (∑ i : I, s i) = exponentSum w := by
    rw [← List.sum_ofFn]
    change (List.ofFn (Prod.fst ∘ l.get)).sum = _
    rw [← List.map_ofFn,List.ofFn_get]
    exact (syllableEval_exponent l).symm.trans (congrArg (fun z : FreeProd A ↦ toAdd (Coprod.snd z)) heval)
  have hsum : (∑ i : I, s i)=1 ∨ (∑ i : I, s i) = -1 := by rw [hsumEq]; exact hw
  apply relator_normalClosure_coefficient_eq_one ρ hρ a s hs hsum i is hc hn hcover g
  rw [heval']
  exact hg

universe u

end Kervaire

end
end

end OAI

-- ---- platform node ----
open OAI OAI.Kervaire
open Monoid Multiplicative Equiv
open KervaireRibbon
open scoped Classical


theorem solution : type_of% @_root_.OAI.Kervaire.normalClosure_coefficient_eq_one := @_root_.OAI.Kervaire.normalClosure_coefficient_eq_one
