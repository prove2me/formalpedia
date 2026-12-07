-- Prove2me | solution 1 for ShallowSym.shift_count
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:22:44.600233+00:00
-- url     : https://prove2.me/submissions/8a9ecb9e-578f-4f1a-b11f-f18bb247433a

import Mathlib
import Definitions.hex_43.hex_73.Def_ShallowSym_ShiftConstraint
import Definitions.hex_f2.hex_c1.Def_ShallowSym_TestPasses

set_option autoImplicit false

namespace SSC
open ShallowSym

theorem sum_blockWeight {n k : ℕ} (β : Fin n → Fin k) (x : Cube n) :
    ∑ i, blockWeight β x i = weight x := by
  classical
  unfold blockWeight weight
  rw [Finset.card_eq_sum_card_fiberwise (f := β) (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; ext j; simp [and_comm]

theorem sum_zmod (m : ℕ) : ∑ z : ZMod (m + 1), z = (((m + 1).choose 2 : ℕ) : ZMod (m + 1)) := by
  have h1 : ∑ z : ZMod (m + 1), z = ∑ z : Fin (m + 1), (((z : ℕ) : ℕ) : ZMod (m + 1)) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    exact (ZMod.natCast_zmod_val z).symm
  rw [h1, Fin.sum_univ_eq_sum_range (fun i => ((i : ℕ) : ZMod (m + 1))), ← Nat.cast_sum,
    Finset.sum_range_id, Nat.choose_two_right]

open Classical in
theorem part1 (m t : ℕ) :
    (Finset.univ.filter (fun s : Fin (m + 1) → ZMod (m + 1) => ShiftConstraint (m + 1) t s)).card =
      (m + 1) ^ m := by
  classical
  set c : ZMod (m + 1) := (((m + 1).choose 2 : ℕ) : ZMod (m + 1)) - ((t : ℕ) : ZMod (m + 1))
  have hcard : (Finset.univ : Finset (Fin m → ZMod (m + 1))).card = (m + 1) ^ m := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [← hcard]
  symm
  apply Finset.card_bij (fun u _ => (Fin.snoc u (c - ∑ i, u i) : Fin (m + 1) → ZMod (m + 1)))
  · intro u _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold ShiftConstraint
    rw [Fin.sum_univ_castSucc]
    simp [c]
  · intro u _ v _ h
    have := congrArg Fin.init h
    simpa [Fin.init_snoc] using this
  · intro s hs
    rw [Finset.mem_filter] at hs
    replace hs := hs.2
    unfold ShiftConstraint at hs
    refine ⟨Fin.init s, Finset.mem_univ _, ?_⟩
    have hlast : s (Fin.last m) = c - ∑ i, Fin.init s i := by
      rw [Fin.sum_univ_castSucc] at hs
      simp only [c, ← hs, Fin.init]; ring
    rw [← hlast]
    exact Fin.snoc_init_self s

open Classical in
theorem part2 (m t n : ℕ) (β : Fin n → Fin (m + 1)) (x : Cube n)
    (hx : ((weight x : ℕ) : ZMod (m + 1)) = ((t : ℕ) : ZMod (m + 1))) :
    (Finset.univ.filter (fun s : Fin (m + 1) → ZMod (m + 1) =>
      ShiftConstraint (m + 1) t s ∧ TestPasses β s x)).card = (m + 1).factorial := by
  classical
  set w : Fin (m + 1) → ZMod (m + 1) := fun i => ((blockWeight β x i : ℕ) : ZMod (m + 1)) with hw
  -- injectivity forces the constraint
  have hforce : ∀ s : Fin (m + 1) → ZMod (m + 1), TestPasses β s x → ShiftConstraint (m + 1) t s := by
    intro s hs
    unfold TestPasses at hs
    have hbij : Function.Bijective (fun i : Fin (m + 1) => w i + s i) := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hs, by simp⟩
    have hsum : ∑ i, (w i + s i) = ∑ z : ZMod (m + 1), z :=
      Fintype.sum_equiv (Equiv.ofBijective _ hbij) _ _ (fun _ => rfl)
    rw [Finset.sum_add_distrib, sum_zmod] at hsum
    have hwsum : ∑ i, w i = ((weight x : ℕ) : ZMod (m + 1)) := by
      simp only [hw]; rw [← Nat.cast_sum, sum_blockWeight]
    rw [hwsum, hx] at hsum
    unfold ShiftConstraint
    rw [← hsum]; ring
  have hfilt : (Finset.univ.filter (fun s : Fin (m + 1) → ZMod (m + 1) =>
      ShiftConstraint (m + 1) t s ∧ TestPasses β s x)) =
      Finset.univ.filter (fun s : Fin (m + 1) → ZMod (m + 1) => TestPasses β s x) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hforce s h, h⟩⟩
  rw [hfilt]
  have hemb : (Finset.univ.filter (fun f : Fin (m + 1) → ZMod (m + 1) => Function.Injective f)).card =
      (m + 1).factorial := by
    rw [← Fintype.card_subtype,
      Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin (m + 1)) (ZMod (m + 1))),
      Fintype.card_embedding_eq, ZMod.card, Fintype.card_fin, Nat.descFactorial_self]
  rw [← hemb]
  apply Finset.card_bij (fun s _ => fun i => w i + s i)
  · intro s hs
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨Finset.mem_univ _, hs.2⟩
  · intro s _ s' _ h
    funext i
    have := congrFun h i
    simpa using this
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    refine ⟨fun i => f i - w i, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold TestPasses
      convert hf using 2 with i
      simp only [hw]; ring
    · funext i; ring

end SSC

open Classical ShallowSym in
theorem solution {n k : ℕ} [NeZero k] (t : ℕ) (β : Fin n → Fin k) (x : Cube n)
    (hx : ((weight x : ℕ) : ZMod k) = ((t : ℕ) : ZMod k)) :
    (Finset.univ.filter (fun s : Fin k → ZMod k => ShiftConstraint k t s)).card = k ^ (k - 1) ∧
    (Finset.univ.filter (fun s : Fin k → ZMod k =>
      ShiftConstraint k t s ∧ TestPasses β s x)).card = k.factorial := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := NeZero.ne k; omega⟩
  refine ⟨?_, ?_⟩
  · rw [SSC.part1 m t]; simp
  · convert SSC.part2 m t n β x hx
