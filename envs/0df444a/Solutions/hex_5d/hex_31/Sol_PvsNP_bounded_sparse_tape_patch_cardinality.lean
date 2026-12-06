-- Prove2me | solution 1 for PvsNP.bounded_sparse_tape_patch_cardinality
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T17:25:51.106963+00:00
-- url     : https://prove2.me/submissions/885fca78-dd1c-403d-8be7-a18c2d143390

import Mathlib

set_option autoImplicit false

namespace PvsNP.SparseLiveWindowStateBound

abbrev Support (width live : ℕ) := ↥((Finset.univ : Finset (Fin width)).powersetCard live)

abbrev Patch (width live alphabet : ℕ) :=
  Σ support : Support width live, (↥support.val → Fin alphabet)

/-- For one exact support size, there is one choice of nondefault payload
at each supported address. -/
theorem card_patch (width live alphabet : ℕ) :
    Fintype.card (Patch width live alphabet) = width.choose live * alphabet ^ live := by
  classical
  rw [Fintype.card_sigma]
  have fibers (S : Support width live) :
      Fintype.card (↥S.val → Fin alphabet) = alphabet ^ live := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact congrArg (alphabet ^ ·) (Finset.mem_powersetCard.mp S.prop).2
  simp_rw [fibers]
  simp [Support, Finset.card_powersetCard]

/-- Exact patches of every size at most a bound have the expected
binomial population. The total includes the all-default tape. -/
theorem card_bounded_patch (width live alphabet : ℕ) :
    Fintype.card (Σ e : Fin (live + 1), Patch width e.val alphabet) =
      ∑ e : Fin (live + 1), width.choose e.val * alphabet ^ e.val := by
  classical
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun e _ => card_patch width e.val alphabet)

/-- Reserving one block of addresses per deviation already yields the
familiar binomial lower bound for sparse choices. -/
theorem block_choices_le_choose (blocks perBlock : ℕ) :
    perBlock ^ blocks ≤ (blocks * perBlock).choose blocks := by
  classical
  let index : Fin blocks × Fin perBlock ≃ Fin (blocks * perBlock) := finProdFinEquiv
  let image (f : Fin blocks → Fin perBlock) : Finset (Fin (blocks * perBlock)) :=
    Finset.univ.image fun i : Fin blocks => index (i, f i)
  let encode (f : Fin blocks → Fin perBlock) : Support (blocks * perBlock) blocks :=
    ⟨image f, by
      have inj : Function.Injective (fun i : Fin blocks => index (i, f i)) :=
        fun _ _ h => congrArg Prod.fst (index.injective h)
      simp [image, Finset.card_image_of_injective _ inj]⟩
  have inj : Function.Injective encode := by
    intro f g same
    have eq : image f = image g := congrArg Subtype.val same
    funext i
    have before : index (i, f i) ∈ image f :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have after : index (i, f i) ∈ image g := eq ▸ before
    obtain ⟨j, _, imageEq⟩ := Finset.mem_image.mp after
    have pair := index.injective imageEq
    have atI : j = i := congrArg Prod.fst pair
    subst j
    exact (congrArg Prod.snd pair).symm
  simpa [Support, Finset.card_powersetCard, Fintype.card_fun] using
    Fintype.card_le_of_injective encode inj

/-- The unchanged baseline is represented by none. -/
def read {width live alphabet : ℕ} (patch : Patch width live alphabet)
    (address : Fin width) : Option (Fin alphabet) :=
  if h : address ∈ patch.fst.val then some (patch.snd ⟨address, h⟩) else none

theorem read_injective {width live alphabet : ℕ} :
    Function.Injective (read : Patch width live alphabet → Fin width → Option (Fin alphabet)) := by
  rintro ⟨S, f⟩ ⟨T, g⟩ h
  have support : S = T := by
    apply Subtype.ext
    ext i
    have present (p : Patch width live alphabet) :
        (read p i).isSome = true ↔ i ∈ p.fst.val := by
      by_cases here : i ∈ p.fst.val <;> simp [read, here]
    change i ∈ (⟨S, f⟩ : Patch width live alphabet).fst.val ↔
      i ∈ (⟨T, g⟩ : Patch width live alphabet).fst.val
    rw [← present ⟨S, f⟩, ← present ⟨T, g⟩, congrFun h i]
  subst T
  congr
  funext i
  have atIndex := congrFun h i.val
  simpa [read, i.prop] using atIndex

/-- A continuation can query every live address of a patch. An exact
summary of those continuations must retain all patches as distinct states. -/
theorem states_ge_of_exact_reads {width live alphabet : ℕ} {State : Type*} [Fintype State]
    (encode : Patch width live alphabet → State) (query : State → Fin width → Option (Fin alphabet))
    (correct : ∀ p, query (encode p) = read p) :
    width.choose live * alphabet ^ live ≤ Fintype.card State := by
  rw [← card_patch]
  apply Fintype.card_le_of_injective encode
  intro p q equal
  apply read_injective
  rw [← correct, ← correct, equal]

/-- If time-independent transitions give an exact halt trace, every time at
or before the first halt has a different encoded state. -/
theorem encoding_injective_before_halt {State : Type*}
    (atTime : ℕ → State) (step : State → State) (halted : State → Bool)
    (firstHalt : ℕ)
    (tick : ∀ t < firstHalt, atTime (t + 1) = step (atTime t))
    (live : ∀ t < firstHalt, halted (atTime t) = false)
    (terminal : halted (atTime firstHalt) = true) :
    Function.Injective (fun i : Fin (firstHalt + 1) => atTime i.val) := by
  have add (t k : ℕ) (bounded : t + k ≤ firstHalt) :
      atTime (t + k) = step^[k] (atTime t) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show t + (k + 1) = (t + k) + 1 by omega, tick _ (by omega),
        ih (by omega), Function.iterate_succ_apply']
  have impossible (i j : Fin (firstHalt + 1)) (earlier : i.val < j.val)
      (same : atTime i.val = atTime j.val) : False := by
    have jBound : j.val ≤ firstHalt := by omega
    have meet := add j.val (firstHalt - j.val) (by omega)
    have early := add i.val (firstHalt - j.val) (by omega)
    rw [same, ← meet, show j.val + (firstHalt - j.val) = firstHalt by omega] at early
    have h := congrArg halted early
    rw [live _ (by omega), terminal] at h
    contradiction
  intro i j h
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with lt | same | gt
  · exact (impossible i j lt h).elim
  · exact same
  · exact (impossible j i gt h.symm).elim

/-- A long frozen-input execution before halt requires a correspondingly long
deterministic state table if each individual step and the halt predicate
are reproduced. -/
theorem states_ge_of_first_halt {State : Type*} [Fintype State]
    (atTime : ℕ → State) (step : State → State) (halted : State → Bool)
    (firstHalt : ℕ)
    (tick : ∀ t < firstHalt, atTime (t + 1) = step (atTime t))
    (live : ∀ t < firstHalt, halted (atTime t) = false)
    (terminal : halted (atTime firstHalt) = true) :
    firstHalt + 1 ≤ Fintype.card State := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _
    (encoding_injective_before_halt atTime step halted firstHalt tick live terminal)

end PvsNP.SparseLiveWindowStateBound

open scoped BigOperators

theorem solution (width live alphabet : ℕ) :
    let patch := fun slots : ℕ =>
      Σ support : ↥((Finset.univ : Finset (Fin width)).powersetCard slots),
        (↥support.val → Fin alphabet)
    Fintype.card (Σ e : Fin (live + 1), patch e.val) =
      ∑ e : Fin (live + 1), width.choose e.val * alphabet ^ e.val := by
  exact PvsNP.SparseLiveWindowStateBound.card_bounded_patch width live alphabet
