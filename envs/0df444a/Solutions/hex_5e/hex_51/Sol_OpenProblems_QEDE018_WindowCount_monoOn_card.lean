-- Prove2me | solution 1 for OpenProblems.QEDE018.WindowCount.monoOn_card
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:37:33.22337+00:00
-- url     : https://prove2.me/submissions/87bb1125-0082-4f5b-9a34-023fd5aae1e3

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018
import Definitions.hex_59.hex_76.Def_QEDE018_witness
import Definitions.hex_00.hex_50.Def_QEDE018_window

namespace OpenProblems.QEDE018.WindowCount
open scoped BigOperators

/-- A monochromatic tuple records one tile per outside label and one colour per block. -/
private noncomputable def monoOnEquiv {c n m : ℕ} (φ : Fin m ↪ Fin n)
    (Q : Blocks m) (hQ : part Q) :
    {T : Tuple c n // monoOn T φ Q} ≃
      (((Set.range φ)ᶜ : Set (Fin n)) → Fin 4 → Fin c) × (Q → Fin c) := by
  classical
  let block (z : Slot m) : Q := ⟨(hQ.2 z).choose, (hQ.2 z).choose_spec.1.1⟩
  have mem_block (z : Slot m) : z ∈ (block z).val := (hQ.2 z).choose_spec.1.2
  have block_eq {z : Slot m} (B : Q) (hz : z ∈ B.val) : block z = B := by
    apply Subtype.ext
    exact ((hQ.2 z).choose_spec.2 B.val ⟨B.property, hz⟩).symm
  let rep (B : Q) : Slot m := (hQ.1 B.val B.property).choose
  have mem_rep (B : Q) : rep B ∈ B.val := (hQ.1 B.val B.property).choose_spec
  let fill (outside : ((Set.range φ)ᶜ : Set (Fin n)) → Fin 4 → Fin c)
      (color : Q → Fin c) (i : Fin n) (d : Fin 4) :=
    if hi : i ∈ Set.range φ then color (block (hi.choose, d))
    else outside ⟨i, hi⟩ d
  have fill_image (outside color) (s : Fin m) (d : Fin 4) :
      fill outside color (φ s) d = color (block (s, d)) := by
    have hi : φ s ∈ Set.range φ := ⟨s, rfl⟩
    simp only [fill, dif_pos hi, φ.injective hi.choose_spec]
  refine
    { toFun := fun T => (fun i => T.val i.val, fun B => T.val (φ (rep B).1) (rep B).2)
      invFun := fun p => ⟨fill p.1 p.2, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro B hB z w hz hw
    rw [fill_image, fill_image, block_eq ⟨B, hB⟩ hz, block_eq ⟨B, hB⟩ hw]
  · intro T
    apply Subtype.ext
    funext i d
    change fill (fun j => T.val j.val) (fun B => T.val (φ (rep B).1) (rep B).2) i d = T.val i d
    by_cases hi : i ∈ Set.range φ
    · obtain ⟨s, rfl⟩ := hi
      refine (fill_image (fun j => T.val j.val) (fun B => T.val (φ (rep B).1) (rep B).2) s d).trans ?_
      let z : Slot m := (s, d)
      exact T.property _ (block z).property _ z (mem_rep _) (mem_block z)
    · exact dif_neg hi
  · intro p
    apply Prod.ext
    · funext i d
      exact dif_neg i.property
    · funext B
      exact (fill_image p.1 p.2 (rep B).1 (rep B).2).trans
        (congrArg p.2 (block_eq B (mem_rep B)))

/-- Count the independent colours outside the embedding and on its partition blocks. -/
theorem monoOn_card {c n m : ℕ} (φ : Fin m ↪ Fin n) (Q : Blocks m)
    (hQ : part Q) :
    Nat.card {T : Tuple c n // monoOn T φ Q} =
      c ^ (4 * (n - m) + Q.card) := by
  classical
  rw [Nat.card_congr (monoOnEquiv φ Q hQ), Nat.card_prod]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_compl_set, Fintype.card_range, Fintype.card_coe, pow_add, pow_mul]

end OpenProblems.QEDE018.WindowCount

open OpenProblems.QEDE018.WindowCount in
theorem solution {c n m : ℕ} (φ : Fin m ↪ Fin n) (Q : Blocks m)
    (hQ : part Q) :
    Nat.card {T : Tuple c n // monoOn T φ Q} =
      c ^ (4 * (n - m) + Q.card) :=
  monoOn_card φ Q hQ
