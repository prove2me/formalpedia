-- Prove2me | solution 1 for P06_DominantStubExactCoverResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T16:54:38.616976+00:00
-- url     : https://prove2.me/submissions/ef3a7e51-134f-464e-8972-993b3b22d3c2

import Definitions.hex_10.hex_86.Def_P06_DominantStubExactCoverModel

private theorem indexedOldStubCard (profile : List Nat) :
    Fintype.card (IndexedOldStub profile) = profile.sum := by
  classical
  simp [IndexedOldStub]

private noncomputable def dominantStubFiberEquiv
    (profile : List Nat) (a : Fin profile.length) :
    {s : IndexedOldStub profile // s.1 = a} ≃ Fin (profile.get a) where
  toFun s := by
    rcases s with ⟨⟨v, k⟩, hv⟩
    cases hv
    exact k
  invFun k := ⟨⟨a, k⟩, rfl⟩
  left_inv s := by
    rcases s with ⟨⟨v, k⟩, hv⟩
    cases hv
    rfl
  right_inv k := rfl

private theorem matchedTargetEvent
    {α : Type} (d : Nat) (f : α → Fin d)
    (hf : Function.Injective f) (b : Fin d)
    (h : ∃ a, f a = b) :
    dominantScheduleEquiv d f hf (Sum.inr b) =
      Sum.inl (Classical.choose h, true) := by
  classical
  simp [dominantScheduleEquiv, h]

private theorem unmatchedTargetEvent
    {α : Type} (d : Nat) (f : α → Fin d)
    (hf : Function.Injective f) (b : Fin d)
    (h : ∀ a, f a ≠ b) :
    dominantScheduleEquiv d f hf (Sum.inr b) = Sum.inr ⟨b, h⟩ := by
  classical
  simp [dominantScheduleEquiv, h]

private theorem nonDominantStubCard
    (profile : List Nat) (a : Fin profile.length) :
    Fintype.card {s : IndexedOldStub profile // s.1 ≠ a} =
      profile.sum - profile.get a := by
  classical
  let p : IndexedOldStub profile → Prop := fun s => s.1 = a
  have hFiber : Fintype.card {s : IndexedOldStub profile // p s} =
      profile.get a := by
    calc
      _ = Fintype.card (Fin (profile.get a)) :=
        Fintype.card_congr (dominantStubFiberEquiv profile a)
      _ = profile.get a := by simp
  have hcomp := Fintype.card_subtype_compl
    (α := IndexedOldStub profile) p
  rw [hFiber] at hcomp
  simpa [p, indexedOldStubCard] using hcomp

/-- A dominant deficit that can hold all non-dominant occurrences yields an
injective matching and an explicit exact-cover schedule. The schedule says
which source stub is each pair's false endpoint, which unique matched slot is
the true endpoint, and that precisely unmatched dominant slots are
singletons. -/
private theorem dominantStubExactCoverFromCapacity
    (profile : List Nat) (a : Fin profile.length)
    (hCapacity : profile.sum - profile.get a ≤ profile.get a) :
    ∃ f : {s : IndexedOldStub profile // s.1 ≠ a} → Fin (profile.get a),
      ∃ hf : Function.Injective f,
        DominantProfileScheduleSpec profile a f hf := by
  classical
  let α := {s : IndexedOldStub profile // s.1 ≠ a}
  have hCard : Fintype.card α = profile.sum - profile.get a := by
    simpa [α] using nonDominantStubCard profile a
  let e : α ≃ Fin (profile.sum - profile.get a) :=
    Fintype.equivFinOfCardEq hCard
  let f : α → Fin (profile.get a) := fun s => Fin.castLE hCapacity (e s)
  have hf : Function.Injective f := by
    intro s t hst
    apply e.injective
    apply Fin.ext
    have hval := congrArg Fin.val hst
    simpa [f, Fin.castLE] using hval
  refine ⟨f, hf, ?_⟩
  unfold DominantProfileScheduleSpec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    simp [f, dominantProfileScheduleEquiv, dominantStubSplitEquiv,
      dominantScheduleEquiv, s.property]
  · intro s
    simp [f, dominantProfileScheduleEquiv, dominantStubSplitEquiv,
      dominantScheduleEquiv, s.property]
  · intro s
    simp [f, dominantProfileScheduleEquiv, dominantStubSplitEquiv,
      dominantScheduleEquiv, s.property]
  · intro k h
    have hsplit :
        (dominantStubSplitEquiv profile a).symm
          (⟨a, k⟩ : IndexedOldStub profile) = Sum.inr k := by
      simp [dominantStubSplitEquiv]
    change dominantScheduleEquiv (profile.get a) f hf
      ((dominantStubSplitEquiv profile a).symm ⟨a, k⟩) =
      Sum.inl (Classical.choose h, true)
    rw [hsplit]
    exact matchedTargetEvent (profile.get a) f hf k h
  · intro k h s hs
    apply hf
    exact hs.trans (Classical.choose_spec h).symm
  · intro k h
    have hsplit :
        (dominantStubSplitEquiv profile a).symm
          (⟨a, k⟩ : IndexedOldStub profile) = Sum.inr k := by
      simp [dominantStubSplitEquiv]
    change dominantScheduleEquiv (profile.get a) f hf
      ((dominantStubSplitEquiv profile a).symm ⟨a, k⟩) =
      Sum.inr ⟨k, h⟩
    rw [hsplit]
    exact unmatchedTargetEvent (profile.get a) f hf k h
  · intro k h
    simp [f, dominantProfileScheduleEquiv, dominantStubSplitEquiv,
      dominantScheduleEquiv]

/-- Root solution contract; the platform problem declaration has the same
name and statement. -/
theorem solution
    (profile : List Nat) (a : Fin profile.length)
    (hCapacity : profile.sum - profile.get a ≤ profile.get a) :
    ∃ f : {s : IndexedOldStub profile // s.1 ≠ a} → Fin (profile.get a),
      ∃ hf : Function.Injective f,
        DominantProfileScheduleSpec profile a f hf :=
  dominantStubExactCoverFromCapacity profile a hCapacity

#print axioms dominantStubExactCoverFromCapacity
#print axioms solution
