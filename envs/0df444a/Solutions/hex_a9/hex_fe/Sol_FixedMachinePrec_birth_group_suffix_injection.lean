-- Prove2me | solution 1 for FixedMachinePrec.birth_group_suffix_injection
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-03T15:31:16.720076+00:00
-- url     : https://prove2.me/submissions/c322f9e4-f7ac-4163-afa2-02e25e6c9ccb

import Definitions.hex_5d.hex_c4.Def_FixedMachinePrec_BirthGroups
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula

open FixedMachinePrec

private theorem retained_refines {N : ℕ} (p : Fin N → Fin N → Prop)
    (front tail : List (Finset (Fin N))) (head part : Finset (Fin N))
    (subset : part ⊆ head) (partUp : BirthGroupUpset p part)
    (ups : ∀ B ∈ tail, BirthGroupUpset p B) :
    BirthGroupRefinement p (List.replicate front.length ∅ ++ part :: tail)
      (front ++ head :: tail) := by
  have same : BirthGroupRefinement p tail tail := by
    induction tail with
    | nil => exact List.Forall₂.nil
    | cons B bs ih =>
      exact List.Forall₂.cons ⟨Finset.Subset.refl _,ups B (by simp)⟩
        (ih (fun C hc => ups C (by simp [hc])))
  have last : BirthGroupRefinement p (part :: tail) (head :: tail) :=
    List.Forall₂.cons ⟨subset,partUp⟩ same
  induction front with
  | nil => exact last
  | cons A front ih =>
    change List.Forall₂ (fun B A => B ⊆ A ∧ BirthGroupUpset p B)
      (∅ :: (List.replicate front.length ∅ ++ part :: tail))
      (A :: (front ++ head :: tail))
    exact List.Forall₂.cons
      ⟨Finset.empty_subset _,by simp [BirthGroupUpset]⟩ ih


/-- The concrete same-direction update, at birth-group level, is a step in the
finite-update system. A partially retained first group also covers a suffix
starting inside the two-entry switch group. -/
theorem solution {N : ℕ} (p : Fin N → Fin N → Prop) [DecidableRel p]
    (trans : ∀ x y z, p x y → p y z → p x z)
    (W V left right : Finset (Fin N)) (front tail : List (Finset (Fin N)))
    (head part : Finset (Fin N)) (inside : V ⊆ W)
    (subset : part ⊆ head) (partUp : BirthGroupUpset p part)
    (ups : ∀ B ∈ front ++ head :: tail, BirthGroupUpset p B)
    (cover : ∀ B ∈ front ++ head :: tail, B ∩ W ⊆ predCone p right) :
    BirthGroupStep p (W, front ++ head :: tail)
      (V, pruneBirthGroups V (part :: tail ++ [succCone p left \ predCone p right])) ∧
    ∀ (rank : Fin N → ℕ) (h : ℕ),
      (∀ x y, p x y → rank x < rank y) →
      BirthGroupUpset p (head ∩ Atom.rankSuffixSet rank h) := by
  classical
  let J := succCone p left \ predCone p right
  have up : BirthGroupUpset p J := by
    intro x hx y hxy
    obtain ⟨sx,nx⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨a,ha,hax⟩ := (Finset.mem_filter.mp sx).2
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha,trans a x y hax hxy⟩,?_⟩
    intro py
    obtain ⟨b,hb,hyb⟩ := (Finset.mem_filter.mp py).2
    exact nx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hb,trans x y b hxy hyb⟩)
  have fresh : Disjoint J (predCone p right) := Finset.sdiff_disjoint
  have refinement := retained_refines p front tail head part subset partUp
    (fun B hb => ups B (by simp [hb]))
  have step := BirthGroupStep.carry W V (predCone p right) J
    (front ++ head :: tail) (List.replicate front.length ∅ ++ part :: tail)
    inside refinement cover fresh up
  refine ⟨?_,?_⟩
  · simpa [pruneBirthGroups,List.filter_append,List.append_assoc] using step
  · intro rank h monotone x hx y hxy
    obtain ⟨xh,xr⟩ := Finset.mem_inter.mp hx
    have yh := ups head (by simp) x xh y hxy
    have hr : h ≤ rank x := by simpa [Atom.rankSuffixSet] using xr
    exact Finset.mem_inter.mpr ⟨yh,by
      simp only [Atom.rankSuffixSet,Finset.mem_filter,Finset.mem_univ,true_and]
      exact hr.trans (monotone x y hxy).le⟩
