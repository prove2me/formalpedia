-- Prove2me | solution 1 for KarpovKarabekyan2026.scaling_lemma
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T08:06:28.798068+00:00
-- url     : https://prove2.me/submissions/bf02710c-981c-4d46-893c-bf68aa3553d5

import Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
import Mathlib

set_option autoImplicit false

open Finset

namespace KKScalingAux

open KarpovKarabekyan2026

/-- The pattern determined by an arbitrary score function. -/
def patOf {α : Type*} [Fintype α] (s : α → ℕ) : List ℕ :=
  ((univ.image s).sort (· ≤ ·)).map (fun v => (univ.filter (fun z => s z = v)).card)

lemma pattern_eq {n m : ℕ} (P : Profile n m) : pattern P = patOf (bordaScore P) := rfl

lemma patOf_equiv {α β : Type*} [Fintype α] [Fintype β] (e : β ≃ α) (s : α → ℕ) :
    patOf (fun b => s (e b)) = patOf s := by
  unfold patOf
  have h1 : univ.image (fun b => s (e b)) = univ.image s := by
    ext v
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨b, rfl⟩; exact ⟨e b, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨e.symm a, by simp⟩
  rw [h1]
  congr 1
  funext v
  apply Finset.card_bij' (fun b _ => e b) (fun a _ => e.symm a) <;> simp

lemma patOf_shift {α : Type*} [Fintype α] (s : α → ℕ) (c N : ℕ) (hN : 1 ≤ N) :
    patOf (fun x : α × Fin N => s x.1 + c) = (patOf s).map (N * ·) := by
  unfold patOf
  have h1 : univ.image (fun x : α × Fin N => s x.1 + c) =
      (univ.image s).map (addRightEmbedding c) := by
    ext v
    simp only [mem_image, mem_univ, true_and, mem_map, addRightEmbedding_apply, Prod.exists]
    constructor
    · rintro ⟨a, i, rfl⟩; exact ⟨s a, ⟨a, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨a, rfl⟩, rfl⟩; exact ⟨a, ⟨0, by omega⟩, rfl⟩
  rw [h1, ← Finset.map_sort (addRightEmbedding c) (univ.image s) (· ≤ ·) (· ≤ ·)
    (fun a _ b _ => by simp)]
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro v _
  simp only [Function.comp, addRightEmbedding_apply, Nat.add_right_cancel_iff]
  have : (univ.filter (fun x : α × Fin N => s x.1 = v)) =
      (univ.filter (fun z => s z = v)) ×ˢ (univ : Finset (Fin N)) := by
    ext x; simp
  rw [this, card_product, card_univ, Fintype.card_fin, mul_comm]

lemma divmod_inj {k a a' i i' : ℕ} (ha : a < k) (ha' : a' < k)
    (h : a + k * i = a' + k * i') : a = a' ∧ i = i' := by
  have hk : 0 < k := by omega
  have e1 := congrArg (· % k) h
  have e2 := congrArg (· / k) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at e1
  simp only [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt ha',
    zero_add] at e2
  exact ⟨e1, e2⟩

/-- Voter 1's position (0-indexed) of copy `i` of an alternative with base position `p`. -/
def pos0 (h' N : ℕ) (p : ℕ) (i : Fin N) : ℕ := p + 2 * h' * (N - 1 - i)

/-- Voters 2 and 3: bottom-half alternatives stay in the bottom half, top-half ones in the top. -/
def pos12 (h' N : ℕ) (p : ℕ) (i : Fin N) : ℕ :=
  if p < h' then p + h' * i else (p - h') + h' * i + h' * N

lemma pos0_lt {h' N p : ℕ} (i : Fin N) (hp : p < 2 * h') : pos0 h' N p i < 2 * h' * N := by
  unfold pos0
  have hi := i.2
  have : N - 1 - i + 1 ≤ N := by omega
  calc p + 2 * h' * (N - 1 - i) < 2 * h' + 2 * h' * (N - 1 - i) := by omega
    _ = 2 * h' * (N - 1 - i + 1) := by ring
    _ ≤ 2 * h' * N := Nat.mul_le_mul_left _ this

lemma pos0_inj {h' N p p' : ℕ} (i i' : Fin N) (hp : p < 2 * h') (hp' : p' < 2 * h')
    (h : pos0 h' N p i = pos0 h' N p' i') : p = p' ∧ i = i' := by
  unfold pos0 at h
  obtain ⟨h1, h2⟩ := divmod_inj hp hp' h
  refine ⟨h1, Fin.ext ?_⟩
  have := i.2; have := i'.2
  omega

lemma low_lt {h' N p : ℕ} (i : Fin N) (hp : p < h') : p + h' * i < h' * N := by
  have : (i : ℕ) + 1 ≤ N := i.2
  calc p + h' * i < h' + h' * i := by omega
    _ = h' * (i + 1) := by ring
    _ ≤ h' * N := Nat.mul_le_mul_left _ this

lemma pos12_lt {h' N p : ℕ} (i : Fin N) (hp : p < 2 * h') :
    pos12 h' N p i < 2 * h' * N := by
  unfold pos12
  split_ifs with hlt
  · have := low_lt i hlt
    have : h' * N ≤ 2 * h' * N := by nlinarith
    omega
  · have := low_lt (h' := h') (N := N) (p := p - h') i (by omega)
    have : 2 * h' * N = h' * N + h' * N := by ring
    omega

lemma pos12_top_iff {h' N p : ℕ} (i : Fin N) :
    h' * N ≤ pos12 h' N p i ↔ h' ≤ p := by
  unfold pos12
  split_ifs with hlt
  · have := low_lt i hlt
    constructor <;> intro h <;> omega
  · constructor <;> intro _ <;> omega

lemma pos12_inj {h' N p p' : ℕ} (i i' : Fin N) (hp : p < 2 * h') (hp' : p' < 2 * h')
    (h : pos12 h' N p i = pos12 h' N p' i') : p = p' ∧ i = i' := by
  have t1 := (pos12_top_iff (h' := h') (N := N) (p := p) i)
  have t2 := (pos12_top_iff (h' := h') (N := N) (p := p') i')
  unfold pos12 at h t1 t2
  split_ifs at h t1 t2 with ha hb hb
  · obtain ⟨e1, e2⟩ := divmod_inj ha hb h
    exact ⟨e1, Fin.ext e2⟩
  · exfalso; have := low_lt i ha; omega
  · exfalso; have := low_lt i' hb; omega
  · have h2 : (p - h') + h' * i = (p' - h') + h' * i' := by omega
    obtain ⟨e1, e2⟩ := divmod_inj (k := h') (by omega) (by omega) h2
    exact ⟨by omega, Fin.ext e2⟩

lemma sum_map_mul (N : ℕ) (L : List ℕ) : (L.map (N * ·)).sum = N * L.sum := by
  induction L with
  | nil => simp
  | cons a l ih => simp [ih, mul_add]

lemma score_arith {h' N p0 p1 p2 : ℕ} (i : Fin N)
    (c : h' ≤ p1 ↔ p2 < h') :
    (pos0 h' N p0 i + 1) + (pos12 h' N p1 i + 1) + (pos12 h' N p2 i + 1) =
      (p0 + 1) + (p1 + 1) + (p2 + 1) + 3 * (h' * (N - 1)) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, rfl⟩ : ∃ j, N = i + j + 1 := ⟨N - i - 1, by omega⟩
  unfold pos0 pos12
  simp only
  rw [show i + j + 1 - 1 - i = j by omega, show i + j + 1 - 1 = i + j by omega]
  split_ifs with a1 a2 a2
  · exact absurd (c.mpr (by omega)) (by omega)
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp a2)
    rw [Nat.add_sub_cancel_left]; ring
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp a1)
    rw [Nat.add_sub_cancel_left]; ring
  · exact absurd (c.mp (not_lt.mp a1)) a2

end KKScalingAux

open KarpovKarabekyan2026 KKScalingAux in
theorem solution (L : List ℕ) (hL : IsCHPattern L) (N : ℕ) (hN : 1 ≤ N) :
    IsCHPattern (L.map (N * ·)) := by
  obtain ⟨h', hsum, P, hCH, hpat⟩ := hL
  set M := (L.map (N * ·)).sum with hMdef
  have hM : M = L.sum * N := by
    rw [hMdef, sum_map_mul, mul_comm]
  have hM2 : M = 2 * h' * N := by rw [hM, hsum]
  -- alternatives of the new profile: pairs (base alternative, copy index)
  let e : Fin M ≃ Fin L.sum × Fin N := (finCongr hM).trans finProdFinEquiv.symm
  have hb : ∀ (r : Fin 3) (z : Fin L.sum), ((P r z : Fin L.sum) : ℕ) < 2 * h' := by
    intro r z; have := (P r z).2; omega
  -- position functions
  let f : Fin 3 → Fin L.sum × Fin N → ℕ := fun r x =>
    if r = 0 then pos0 h' N (P r x.1) x.2 else pos12 h' N (P r x.1) x.2
  have hf_lt : ∀ r x, f r x < M := by
    intro r x
    rw [hM2]
    simp only [f]
    split_ifs
    · exact pos0_lt _ (hb _ _)
    · exact pos12_lt _ (hb _ _)
  have hf_inj : ∀ r, Function.Injective (f r) := by
    intro r x y hxy
    simp only [f] at hxy
    split_ifs at hxy
    · obtain ⟨h1, h2⟩ := pos0_inj _ _ (hb _ _) (hb _ _) hxy
      exact Prod.ext ((P r).injective (Fin.ext h1)) h2
    · obtain ⟨h1, h2⟩ := pos12_inj _ _ (hb _ _) (hb _ _) hxy
      exact Prod.ext ((P r).injective (Fin.ext h1)) h2
  let g : Fin 3 → Fin M → Fin M := fun r z => ⟨f r (e z), hf_lt r (e z)⟩
  have hg_inj : ∀ r, Function.Injective (g r) := by
    intro r x y hxy
    have := hf_inj r (Fin.ext_iff.mp hxy)
    exact e.injective this
  let Q : Profile 3 M := fun r =>
    Equiv.ofBijective (g r) (Finite.injective_iff_bijective.mp (hg_inj r))
  have hQ : ∀ r z, ((Q r z : Fin M) : ℕ) = f r (e z) := fun _ _ => rfl
  refine ⟨N * h', ?_, Q, ?_, ?_⟩
  · rw [← hMdef, hM2]; ring
  · -- complementary halves
    intro z
    rw [hQ, hQ]
    simp only [f, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, if_false]
    have k1 := pos12_top_iff (h' := h') (N := N) (p := P 1 (e z).1) (e z).2
    have k2 := pos12_top_iff (h' := h') (N := N) (p := P 2 (e z).1) (e z).2
    have c := hCH (e z).1
    rw [mul_comm N h']
    constructor
    · intro h1
      have : h' ≤ ((P 1 (e z).1 : Fin L.sum) : ℕ) := k1.mp (by omega)
      have := c.mp (by omega)
      by_contra hc
      have := k2.mpr (by omega : h' ≤ ((P 2 (e z).1 : Fin L.sum) : ℕ))
      omega
    · intro h2
      by_contra hc
      have hlow1 : ¬ h' ≤ ((P 1 (e z).1 : Fin L.sum) : ℕ) := fun hh => by
        have := k1.mpr hh; omega
      have := (not_congr c).mp (by omega)
      have := k2.mpr (by omega : h' ≤ ((P 2 (e z).1 : Fin L.sum) : ℕ))
      omega
  · -- the pattern scales by N
    have hscore : ∀ z, bordaScore Q z = bordaScore P (e z).1 + 3 * (h' * (N - 1)) := by
      intro z
      simp only [bordaScore, Fin.sum_univ_three, hQ]
      simp only [f, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, if_false,
        if_true]
      have c := hCH (e z).1
      exact score_arith (e z).2 (by omega)
    rw [pattern_eq]
    have : bordaScore Q = fun z => (fun x : Fin L.sum × Fin N =>
        bordaScore P x.1 + 3 * (h' * (N - 1))) (e z) := funext hscore
    rw [this, patOf_equiv e (fun x : Fin L.sum × Fin N => bordaScore P x.1 + 3 * (h' * (N - 1))),
      patOf_shift _ _ _ hN, ← pattern_eq, hpat]
