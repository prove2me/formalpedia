-- Prove2me | solution 1 for CyclicForrelation.Even.mask_flip_bijection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:16:00.014061+00:00
-- url     : https://prove2.me/submissions/348ed04c-0f91-41f4-9b80-7d5afcfa37ee

import Definitions.hex_2c.hex_9e.Def_CyclicForrelation_Even_multiShift

namespace CyclicForrelation.Even.Aux_maskflip

open CyclicForrelation.Even

theorem foldl_xor_init (l : List Bool) (b : Bool) :
    l.foldl xor b = xor b (l.foldl xor false) := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [ih (xor b a), ih (xor false a)]
    cases a <;> cases b <;> simp

theorem foldl_xor_ofFn_xor {k : ℕ} (a b : Fin k → Bool) :
    (List.ofFn (fun j => xor (a j) (b j))).foldl xor false =
      xor ((List.ofFn a).foldl xor false) ((List.ofFn b).foldl xor false) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.foldl_cons]
    rw [foldl_xor_init _ (xor false (xor (a 0) (b 0))), foldl_xor_init _ (xor false (a 0)),
      foldl_xor_init _ (xor false (b 0)), ih (fun i => a i.succ) (fun i => b i.succ)]
    generalize (List.ofFn fun i : Fin k => a i.succ).foldl xor false = A'
    generalize (List.ofFn fun i : Fin k => b i.succ).foldl xor false = B'
    cases a 0 <;> cases b 0 <;> cases A' <;> cases B' <;> rfl

theorem foldl_xor_indicator {k : ℕ} (o : Option (Fin k)) :
    (List.ofFn (fun j => decide (o = some j))).foldl xor false = o.isSome := by
  induction k with
  | zero =>
    cases o with
    | none => simp
    | some j => exact j.elim0
  | succ k ih =>
    rw [List.ofFn_succ, List.foldl_cons, foldl_xor_init]
    cases o with
    | none =>
      have h1 : (List.ofFn fun i : Fin k => decide ((none : Option (Fin (k + 1))) = some i.succ)) =
          List.ofFn fun i : Fin k => decide ((none : Option (Fin k)) = some i) := by
        congr 1
      rw [h1, ih]
      simp
    | some j =>
      refine Fin.cases ?_ (fun j' => ?_) j
      · have h1 : (List.ofFn fun i : Fin k => decide (some (0 : Fin (k + 1)) = some i.succ)) =
            List.ofFn fun i : Fin k => decide ((none : Option (Fin k)) = some i) := by
          congr 1
        rw [h1, ih]
        simp
      · have h1 : (List.ofFn fun i : Fin k => decide (some (j'.succ) = some i.succ)) =
            List.ofFn fun i : Fin k => decide (some j' = some i) := by
          congr 1
          funext i
          simp [Fin.succ_inj]
        rw [h1, ih]
        simp [Fin.succ_ne_zero]

theorem cube_add_add {n : ℕ} (x y : Cube n) : x + y + y = x := by
  funext i
  simp only [Pi.add_apply]
  generalize x i = a
  generalize y i = b
  revert a b
  decide

end CyclicForrelation.Even.Aux_maskflip

open CyclicForrelation.Even CyclicForrelation.Even.Aux_maskflip

theorem solution (n m : ℕ) (hm : 2 ≤ m) (L : List (Fin (2 * m) × Cube n))
    (t : Fin (m - 1) → Cube n) (B : Cube n → Bool) :
    ∃ Φ : (Fin (m - 1) → Cube n → Bool) ≃ (Fin (m - 1) → Cube n → Bool),
      ∀ A, L.map (fun p => plantedTuple t (Φ A) B p.1 p.2) =
        L.map (fun p => plantedTuple t A (fun y =>
          if ((⟨2 * m - 1, by omega⟩, y) ∈ L ∧
            ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L)
          then B y else false) p.1 p.2) := by
  classical
  let Q : Cube n → Fin (m - 1) → Prop := fun y j =>
    (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∉ L
  let miss : Cube n → Option (Fin (m - 1)) := fun y =>
    if h : ∃ j, Q y j then some (Classical.choose h) else none
  let flipAt : Cube n → Option (Fin (m - 1)) := fun y =>
    if B y = true ∧ (⟨2 * m - 1, by omega⟩, y) ∈ L then miss y else none
  let pat : Fin (m - 1) → Cube n → Bool := fun j x => decide (flipAt (x + t j) = some j)
  let Φ : (Fin (m - 1) → Cube n → Bool) ≃ (Fin (m - 1) → Cube n → Bool) :=
    { toFun := fun A j x => xor (A j x) (pat j x)
      invFun := fun A j x => xor (A j x) (pat j x)
      left_inv := fun A => by funext j x; simp
      right_inv := fun A => by funext j x; simp }
  refine ⟨Φ, fun A => ?_⟩
  apply List.map_congr_left
  rintro ⟨i, x⟩ hix
  simp only [plantedTuple]
  split_ifs with h1 h2
  · rfl
  · show xor (A ⟨i.val / 2, h2⟩ x) (pat ⟨i.val / 2, h2⟩ x) = A ⟨i.val / 2, h2⟩ x
    have hp : pat ⟨i.val / 2, h2⟩ x = false := by
      simp only [pat, decide_eq_false_iff_not]
      intro hf
      simp only [flipAt] at hf
      split_ifs at hf with hc
      simp only [miss] at hf
      split_ifs at hf with hex
      have hq := Classical.choose_spec hex
      have he := Option.some_injective _ hf
      rw [he] at hq
      apply hq
      rw [cube_add_add]
      convert hix using 2
      ext
      simp only
      omega
    rw [hp]
    simp
  · have hi : i = ⟨2 * m - 1, by omega⟩ := by
      ext
      simp only
      have := i.isLt
      omega
    have hfin : ((⟨2 * m - 1, by omega⟩ : Fin (2 * m)), x) ∈ L := by
      rw [← hi]; exact hix
    simp only [plantedFinal]
    have hfun : (fun j => (Φ A) j (x + t j)) =
        fun j => xor (A j (x + t j)) (decide (flipAt x = some j)) := by
      funext j
      show xor (A j (x + t j)) (decide (flipAt (x + t j + t j) = some j)) = _
      rw [cube_add_add]
    rw [hfun, foldl_xor_ofFn_xor, foldl_xor_indicator]
    generalize (List.ofFn fun j => A j (x + t j)).foldl xor false = F
    by_cases hall : ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, x + t j) ∈ L
    · have hmiss : miss x = none := by
        simp only [miss]
        rw [dif_neg]
        rintro ⟨j, hj⟩
        exact hj (hall j)
      have hfl : flipAt x = none := by
        simp only [flipAt]
        split_ifs <;> simp [hmiss]
      rw [hfl, if_pos ⟨hfin, hall⟩]
      simp
    · have hex : ∃ j, Q x j := by
        by_contra hne
        apply hall
        intro j
        by_contra hj
        exact hne ⟨j, hj⟩
      have hmiss : (miss x).isSome = true := by
        simp only [miss]
        rw [dif_pos hex]
        rfl
      rw [if_neg (fun h => hall h.2)]
      cases hB : B x
      · have hfl : flipAt x = none := by
          simp only [flipAt]
          rw [if_neg]
          simp [hB]
        rw [hfl]
        simp
      · have hfl : flipAt x = miss x := by
          simp only [flipAt]
          rw [if_pos ⟨hB, hfin⟩]
        rw [hfl, hmiss]
        simp
