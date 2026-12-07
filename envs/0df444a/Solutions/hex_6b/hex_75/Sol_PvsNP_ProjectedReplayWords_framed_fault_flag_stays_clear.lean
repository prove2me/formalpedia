-- Prove2me | solution 1 for PvsNP.ProjectedReplayWords.framed_fault_flag_stays_clear
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T11:27:37.561617+00:00
-- url     : https://prove2.me/submissions/8451184f-8854-4da7-bb97-389d1fdd53bc

import Mathlib

set_option autoImplicit false

namespace PvsNP.ProjectedReplayWords

/-- A projection need only be checked on the physical action table.
Inverses and concatenations preserve the same projection. -/
theorem project_word_of_generators {Label Physical Work : Type}
    (physical : FreeGroup Label →* Equiv.Perm Physical)
    (work : FreeGroup Label →* Equiv.Perm Work) (project : Physical → Work)
    (onLabel : ∀ a x, project (physical (FreeGroup.of a) x) =
      work (FreeGroup.of a) (project x)) :
    ∀ w x, project (physical w x) = work w (project x) := by
  intro w
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of a => exact onLabel a
  | inv_of a forward =>
    intro x
    simp only [map_inv]
    apply (work (FreeGroup.of a)).injective
    change work (FreeGroup.of a) (project ((physical (FreeGroup.of a)).symm x)) =
      work (FreeGroup.of a) ((work (FreeGroup.of a)).symm (project x))
    rw [← forward]
    simp
  | mul u v left right =>
    intro x
    simp only [map_mul, Equiv.Perm.mul_apply]
    rw [left, right]

/-- The chronological composition is reset after first, then replay.
Only the projected work state must be restored. -/
theorem replay_readout_of_decoded_words {Label Physical Work G Out : Type}
    [Group G] (physical : FreeGroup Label →* Equiv.Perm Physical)
    (decode : FreeGroup Label →* G) (action : G →* Equiv.Perm Work)
    (project : Physical → Work) (observe : Work → Out)
    (onLabel : ∀ a x, project (physical (FreeGroup.of a) x) =
      action (decode (FreeGroup.of a)) (project x))
    (first reset replay : FreeGroup Label) (seed : Physical)
    (cleanup : decode (reset * first) = 1)
    (same : decode replay = decode first) :
    observe (project (physical first seed)) =
      observe (project (physical replay (physical reset (physical first seed)))) := by
  have compat := project_word_of_generators physical (action.comp decode) project onLabel
  simp only [MonoidHom.comp_apply] at compat
  have restored : project (physical reset (physical first seed)) = project seed := by
    rw [← Equiv.Perm.mul_apply, ← map_mul, compat, cleanup, map_one, Equiv.Perm.one_apply]
  rw [compat, compat, restored, same]

/-- A verified driver may change the physical seed and recipe in every
block. Its framed mismatch flag is preserved when the decoded cleanup
and replay obligations hold at each block. -/
theorem fault_free_from_recipe_equalities {Label Physical Work G : Type} [Group G]
    (physical : FreeGroup Label →* Equiv.Perm Physical)
    (decode : FreeGroup Label →* G) (action : G →* Equiv.Perm Work)
    (project : Physical → Work) (observe : Work → Bool)
    (onLabel : ∀ a x, project (physical (FreeGroup.of a) x) =
      action (decode (FreeGroup.of a)) (project x))
    (first reset replay : ℕ → FreeGroup Label) (seed : ℕ → Physical)
    (fault : ℕ → Bool) (blocks : ℕ)
    (initial : fault 0 = false)
    (update : ∀ i < blocks, fault (i+1) =
      (fault i || (observe (project (physical (first i) (seed i))) !=
        observe (project (physical (replay i) (physical (reset i) (physical (first i) (seed i))))))))
    (cleanup : ∀ i < blocks, decode (reset i * first i) = 1)
    (same : ∀ i < blocks, decode (replay i) = decode (first i)) :
    fault blocks = false := by
  have safe : ∀ n ≤ blocks, fault n = false := by
    intro n
    induction n with
    | zero => exact fun _ => initial
    | succ i ih =>
      intro within
      have before : i < blocks := Nat.lt_of_succ_le within
      rw [update i before, ih (Nat.le_of_lt before),
        replay_readout_of_decoded_words physical decode action project observe onLabel
          (first i) (reset i) (replay i) (seed i) (cleanup i before) (same i before)]
      simp
  exact safe blocks (Nat.le_refl _)

universe u

/-- A common starting point and an opaque action can realize every
assignment that is constant on the equal-recipe classes. -/
theorem realize_class_assignment {I Out : Type} {G : Type u} [Group G]
    (recipe : I → G) (values : I → Out) (fallback : Out)
    (consistent : ∀ i j, recipe i = recipe j → values i = values j) :
    ∃ observe : G → Out, ∀ i, observe (recipe i) = values i := by
  classical
  let read : G → Out := fun g => if h : ∃ i, recipe i = g then values h.choose else fallback
  refine ⟨read, ?_⟩
  intro i
  have existsIndex : ∃ j, recipe j = recipe i := ⟨i, rfl⟩
  exact (dif_pos existsIndex).trans (consistent existsIndex.choose i existsIndex.choose_spec)

/-- Equality of recipes captures exactly what arbitrary permutation
semantics with arbitrary observation can force on a family of outputs. -/
theorem universal_readout_iff_class_assignments {I Out : Type} {G : Type u} [Group G]
    (recipe : I → G) (fallback : Out) (terminal : (I → Out) → Prop) :
    (∀ (Work : Type u) (action : G →* Equiv.Perm Work) (seed : Work) (observe : Work → Out),
      terminal (fun i => observe (action (recipe i) seed))) ↔
    (∀ values : I → Out, (∀ i j, recipe i = recipe j → values i = values j) → terminal values) := by
  constructor
  · intro universal values consistent
    obtain ⟨observe, observes⟩ := realize_class_assignment recipe values fallback consistent
    have result := universal G (MulAction.toPermHom G G) 1 observe
    have equal : (fun i => observe ((MulAction.toPermHom G G) (recipe i) 1)) = values := by
      funext i
      change observe (recipe i * 1) = values i
      simpa using observes i
    rwa [equal] at result
  · intro fromClasses Work action seed observe
    apply fromClasses
    intro i j h
    rw [h]

#print axioms fault_free_from_recipe_equalities
#print axioms universal_readout_iff_class_assignments

end PvsNP.ProjectedReplayWords

theorem solution {Label Physical Work G : Type} [Group G]
    (physical : FreeGroup Label →* Equiv.Perm Physical)
    (decode : FreeGroup Label →* G) (action : G →* Equiv.Perm Work)
    (project : Physical → Work) (observe : Work → Bool)
    (onLabel : ∀ a x, project (physical (FreeGroup.of a) x) =
      action (decode (FreeGroup.of a)) (project x))
    (first reset replay : ℕ → FreeGroup Label) (seed : ℕ → Physical)
    (fault : ℕ → Bool) (blocks : ℕ)
    (initial : fault 0 = false)
    (update : ∀ i < blocks, fault (i+1) =
      (fault i || (observe (project (physical (first i) (seed i))) !=
        observe (project (physical (replay i) (physical (reset i) (physical (first i) (seed i))))))))
    (cleanup : ∀ i < blocks, decode (reset i * first i) = 1)
    (same : ∀ i < blocks, decode (replay i) = decode (first i)) :
    fault blocks = false := by
  exact PvsNP.ProjectedReplayWords.fault_free_from_recipe_equalities physical decode action project observe onLabel
    first reset replay seed fault blocks initial update cleanup same

#print axioms solution
