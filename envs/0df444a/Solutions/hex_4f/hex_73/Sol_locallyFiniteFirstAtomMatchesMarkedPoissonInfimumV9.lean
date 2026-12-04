-- Prove2me | solution 1 for locallyFiniteFirstAtomMatchesMarkedPoissonInfimumV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:58:38.44816+00:00
-- url     : https://prove2.me/submissions/fa5e5cf2-60ed-46ab-b03a-4af90ec662dc

import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Set Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {E : Type} (S : Set (NNReal × E)) (first : Option (NNReal × E))
    (hp : ∀ a ∈ S, 0 < a.1) (hf : ∀ t : NNReal, {a ∈ S | a.1 ≤ t}.Finite)
    (he : first = none ↔ S = ∅)
    (hmin : ∀ a, first = some a → a ∈ S ∧ ∀ b ∈ S, a.1 ≤ b.1) :
    let C (t : NNReal) (B : Set E) := {a ∈ S | a.1 ≤ t ∧ a.2 ∈ B}.ncard
    let σ := sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | 0 < t ∧ 0 < C t univ})
    σ = (match first with | none => (⊤ : WithTop NNReal) | some a => (a.1 : WithTop NNReal)) ∧
      (σ = ⊤ → first.map Prod.snd = none) ∧
      (σ ≠ ⊤ → ∃ x : E, first.map Prod.snd = some x ∧ x ∈ univ ∧ 0 < C (σ.untopD 0) {x}) := by
  classical
  dsimp only
  let C (t : NNReal) (B : Set E) := {a ∈ S | a.1 ≤ t ∧ a.2 ∈ B}.ncard
  let D : Set (WithTop NNReal) := (fun t : NNReal => (t : WithTop NNReal)) '' {t | 0 < t ∧ 0 < C t univ}
  have hC (t : NNReal) (B : Set E) :
      0 < C t B ↔ ∃ b ∈ S, b.1 ≤ t ∧ b.2 ∈ B := by
    have hfin : {a ∈ S | a.1 ≤ t ∧ a.2 ∈ B}.Finite := (hf t).subset (fun a ha => ⟨ha.1,ha.2.1⟩)
    exact Set.ncard_pos hfin
  cases first with
  | none =>
    have hs := he.mp rfl
    have ed : D = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨u,⟨_,hu⟩,_⟩
      obtain ⟨b,hb,_⟩ := (hC _ _).mp hu
      simpa [hs] using hb
    change sInf D = ⊤ ∧ _ ∧ _
    have hd : sInf D = ⊤ := by rw [ed,sInf_empty]
    exact ⟨hd,fun _ => rfl,fun h => (h hd).elim⟩
  | some a =>
    obtain ⟨ha,hm⟩ := hmin a rfl
    have hda : (a.1 : WithTop NNReal) ∈ D :=
      ⟨a.1,⟨hp a ha,(hC _ _).mpr ⟨a,ha,le_rfl,mem_univ _⟩⟩,rfl⟩
    have e : sInf D = (a.1 : WithTop NNReal) := by
      refine le_antisymm (sInf_le hda) (le_sInf ?_)
      rintro t ⟨s,⟨_,hs⟩,rfl⟩
      obtain ⟨b,hb,hbs,_⟩ := (hC _ _).mp hs
      exact WithTop.coe_le_coe.mpr ((hm b hb).trans hbs)
    change sInf D = (a.1 : WithTop NNReal) ∧ (sInf D = ⊤ → _) ∧ (sInf D ≠ ⊤ → _)
    rw [e]
    refine ⟨rfl,fun h => False.elim (WithTop.coe_ne_top h),fun _ => ⟨a.2,rfl,mem_univ _,?_⟩⟩
    exact (hC _ _).mpr ⟨a,ha,le_rfl,rfl⟩
