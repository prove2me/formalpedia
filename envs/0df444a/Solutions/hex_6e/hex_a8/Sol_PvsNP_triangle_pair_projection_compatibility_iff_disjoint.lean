-- Prove2me | solution 1 for PvsNP.triangle_pair_projection_compatibility_iff_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T17:54:57.199643+00:00
-- url     : https://prove2.me/submissions/47832d6c-49e1-4030-84ef-6446b50f5804

import Mathlib

set_option autoImplicit false

namespace PvsNP.TriangleProjectionDisjoint

inductive Event
  | a | b | c
  deriving DecidableEq

open Event

def keepAB : Event → Bool
  | c => false
  | _ => true

def keepBC : Event → Bool
  | a => false
  | _ => true

def keepCA : Event → Bool
  | b => false
  | _ => true

def blockAB (bit : Bool) : List Event :=
  if bit then [a, b] else [b, a]

def blockBC (bit : Bool) : List Event :=
  if bit then [b, c] else [c, b]

def projectAB (left : List Bool) : List Event :=
  left.flatMap blockAB

def projectBC (right : List Bool) : List Event :=
  right.flatMap blockBC

def projectCA (left : List Bool) : List Event :=
  left.flatMap (fun _ => [c, a])

def compatible (left right : List Bool) : Prop :=
  ∃ word : List Event,
    word.filter keepAB = projectAB left ∧
    word.filter keepBC = projectBC right ∧
    word.filter keepCA = projectCA left

private def block (left right : Bool) : List Event :=
  match left, right with
  | false, false => [c, b, a]
  | false, true => [b, c, a]
  | true, false => [c, a, b]
  | true, true => []

private theorem block_projections (left right : Bool) (valid : (left, right) ≠ (true, true)) :
    (block left right).filter keepAB = blockAB left ∧
    (block left right).filter keepBC = blockBC right ∧
    (block left right).filter keepCA = [c, a] := by
  cases left <;> cases right <;> simp_all [List.filter_cons, block, keepAB, keepBC, keepCA, blockAB, blockBC]

private theorem peel (left right : Bool) (ab bc ca word : List Event)
    (hab : word.filter keepAB = blockAB left ++ ab)
    (hbc : word.filter keepBC = blockBC right ++ bc)
    (hca : word.filter keepCA = c :: a :: ca) :
    (left, right) ≠ (true, true) ∧
      ∃ tail : List Event,
        tail.filter keepAB = ab ∧ tail.filter keepBC = bc ∧ tail.filter keepCA = ca := by
  cases word with
  | nil => cases left <;> simp [blockAB] at hab
  | cons first rest =>
      cases rest with
      | nil =>
          cases first <;> cases left <;> simp [List.filter_cons, blockAB, keepAB] at hab
      | cons second rest =>
          cases rest with
          | nil =>
              cases first <;> cases second <;> cases left <;> cases right <;>
                simp_all [List.filter_cons, keepAB, keepCA, blockAB]
          | cons third tail =>
              cases first <;> cases second <;> cases third <;> cases left <;> cases right <;>
                simp_all [List.filter_cons, keepAB, keepBC, keepCA, blockAB, blockBC] <;> exact ⟨tail, hab, hbc, hca⟩

/-- The pair projections on the fixed fully dependent triangle admit a
common word precisely when the encoded equal-length bit strings are disjoint. -/
theorem compatible_iff_disjoint (left right : List Bool) (sameLength : left.length = right.length) :
    compatible left right ↔ (true, true) ∉ left.zip right := by
  induction left generalizing right with
  | nil =>
      have empty : right = [] := List.length_eq_zero_iff.mp (by simpa using sameLength.symm)
      subst right
      constructor
      · simp
      · intro _
        exact ⟨[], rfl, rfl, rfl⟩
  | cons x left ih =>
      cases right with
      | nil => simp at sameLength
      | cons y right =>
          have shorter : left.length = right.length := by simpa using sameLength
          constructor
          · rintro ⟨word, hab, hbc, hca⟩
            obtain ⟨noOverlap, tail, tab, tbc, tca⟩ :=
              peel x y (projectAB left) (projectBC right) (projectCA left) word hab hbc hca
            have rest := (ih right shorter).mp ⟨tail, tab, tbc, tca⟩
            simpa [List.zip, Ne, eq_comm] using And.intro noOverlap rest
          · intro noBoth
            have safe : (x, y) ≠ (true, true) ∧ (true, true) ∉ left.zip right := by
              simpa [List.zip, Ne, eq_comm] using noBoth
            obtain ⟨tail, tab, tbc, tca⟩ := (ih right shorter).mpr safe.2
            obtain ⟨pab, pbc, pca⟩ := block_projections x y safe.1
            refine ⟨block x y ++ tail, ?_, ?_, ?_⟩
            · simp only [List.filter_append, pab, tab, projectAB, List.flatMap_cons]
            · simp only [List.filter_append, pbc, tbc, projectBC, List.flatMap_cons]
            · simp only [List.filter_append, pca, tca, projectCA, List.flatMap_cons]

end PvsNP.TriangleProjectionDisjoint

open PvsNP.TriangleProjectionDisjoint

theorem solution (left right : List Bool) (sameLength : left.length = right.length) :
    (∃ word : List (Fin 3),
      word.filter (fun i => decide (i ≠ 2)) = left.flatMap (fun b => if b then [0, 1] else [1, 0]) ∧
      word.filter (fun i => decide (i ≠ 0)) = right.flatMap (fun b => if b then [1, 2] else [2, 1]) ∧
      word.filter (fun i => decide (i ≠ 1)) = left.flatMap (fun _ => [2, 0])) ↔
      (true, true) ∉ left.zip right := by
  have transfer :
      (∃ word : List (Fin 3),
        word.filter (fun i => decide (i ≠ 2)) = left.flatMap (fun b => if b then [0, 1] else [1, 0]) ∧
        word.filter (fun i => decide (i ≠ 0)) = right.flatMap (fun b => if b then [1, 2] else [2, 1]) ∧
        word.filter (fun i => decide (i ≠ 1)) = left.flatMap (fun _ => [2, 0])) ↔
        compatible left right := by
    let code : Event ≃ Fin 3 :=
      { toFun := fun e => match e with | .a => 0 | .b => 1 | .c => 2
        invFun := fun i => if i = 0 then .a else if i = 1 then .b else .c
        left_inv := by intro e; cases e <;> decide
        right_inv := by intro i; fin_cases i <;> decide }
    have ab : (fun i : Fin 3 => decide (i ≠ 2)) ∘ code = keepAB := by
      funext e
      cases e <;> decide
    have bc : (fun i : Fin 3 => decide (i ≠ 0)) ∘ code = keepBC := by
      funext e
      cases e <;> decide
    have ca : (fun i : Fin 3 => decide (i ≠ 1)) ∘ code = keepCA := by
      funext e
      cases e <;> decide
    have pab : (projectAB left).map code = left.flatMap (fun b => if b then [0, 1] else [1, 0]) := by
      simp only [projectAB, List.map_flatMap]
      congr 1
      funext b
      cases b <;> rfl
    have pbc : (projectBC right).map code = right.flatMap (fun b => if b then [1, 2] else [2, 1]) := by
      simp only [projectBC, List.map_flatMap]
      congr 1
      funext b
      cases b <;> rfl
    have pca : (projectCA left).map code = left.flatMap (fun _ => [2, 0]) := by
      simp only [projectCA, List.map_flatMap]
      rfl
    constructor
    · rintro ⟨w, hab, hbc, hca⟩
      have roundTrip : (w.map code.symm).map code = w := by simp [List.map_map, Function.comp_def]
      refine ⟨w.map code.symm, ?_, ?_, ?_⟩
      · apply List.map_injective_iff.mpr code.injective
        rw [pab, ← ab, ← List.filter_map, roundTrip, hab]
      · apply List.map_injective_iff.mpr code.injective
        rw [pbc, ← bc, ← List.filter_map, roundTrip, hbc]
      · apply List.map_injective_iff.mpr code.injective
        rw [pca, ← ca, ← List.filter_map, roundTrip, hca]
    · rintro ⟨w, hab, hbc, hca⟩
      exact ⟨w.map code, by rw [List.filter_map, ab, hab, pab],
        by rw [List.filter_map, bc, hbc, pbc], by rw [List.filter_map, ca, hca, pca]⟩
  exact transfer.trans
    (PvsNP.TriangleProjectionDisjoint.compatible_iff_disjoint left right sameLength)
