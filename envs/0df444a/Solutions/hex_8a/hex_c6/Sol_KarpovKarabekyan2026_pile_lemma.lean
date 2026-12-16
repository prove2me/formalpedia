-- Prove2me | solution 1 for KarpovKarabekyan2026.pile_lemma
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T08:42:29.559023+00:00
-- url     : https://prove2.me/submissions/9420351f-a88e-47c5-9e4e-ab900ae91fda

import Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
import Mathlib

set_option autoImplicit false

open Finset

namespace KKPileAux

open KarpovKarabekyan2026

/-- Prefix sums: `Σ_{i < k} m i`, written as in `finSigmaFinEquiv_apply`. -/
lemma prefix_eq {T : ℕ} (m : Fin T → ℕ) (k : Fin T) :
    ∑ i : Fin k.val, m (Fin.castLE k.2.le i) = ∑ i ∈ univ.filter (fun i : Fin T => i < k), m i := by
  let e : Fin k.val ↪ Fin T := ⟨Fin.castLE k.2.le, Fin.castLE_injective _⟩
  have : univ.filter (fun i : Fin T => i < k) = univ.map e := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.2
  rw [this, Finset.sum_map]
  rfl

lemma le_split {T : ℕ} (m : Fin T → ℕ) (k : Fin T) :
    ∑ i ∈ univ.filter (fun i : Fin T => i.val ≤ k.val), m i =
      ∑ i ∈ univ.filter (fun i : Fin T => i < k), m i + m k := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have : m k = ∑ i, (if k = i then m i else 0) := by rw [Finset.sum_ite_eq]; simp
  rw [this, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy i k with h | h | h
  · have : i.val ≤ k.val := h.le
    simp [this, h, h.ne']
  · subst h; simp
  · have : ¬ i.val ≤ k.val := not_le.mpr h
    simp [this, not_lt.mpr h.le, h.ne]

/-- The voter-2 ballot (0-indexed): even positions go to the top half. -/
def b2f (h : ℕ) (t : ℕ) : ℕ := t / 2 + (if t % 2 = 0 then h else 0)

/-- The voter-3 ballot (0-indexed), read off `κ`. -/
def b3f (h : ℕ) (t s : ℕ) : ℕ := s / 2 + (if t % 2 = 1 then h else 0)

end KKPileAux

open KarpovKarabekyan2026 KKPileAux in
theorem solution (h T : ℕ) (κ : Equiv.Perm (Fin (2 * h)))
    (hκ : ∀ t : Fin (2 * h), Odd (((t : ℕ) + 1) + ((κ t : ℕ) + 1)))
    (m : Fin T → ℕ) (hpos : ∀ k, 0 < m k) (hsum : ∑ k, m k = 2 * h) (g : Fin T → ℤ)
    (hi : ∀ v : ℤ,
      (univ.filter (fun t : Fin (2 * h) =>
          (((((t : ℕ) + 1) + ((κ t : ℕ) + 1) + 1) / 2 : ℕ) : ℤ) = v)).card =
        (univ.filter (fun k : Fin T => g k ≤ v ∧ v < g k + m k)).card)
    (hii : ∀ (k : ℕ) (hk : k + 1 < T),
      g ⟨k, by omega⟩ + ∑ i ∈ univ.filter (fun i : Fin T => i.val ≤ k), (m i : ℤ) <
        g ⟨k + 1, hk⟩ + ∑ i ∈ univ.filter (fun i : Fin T => i.val ≤ k + 1), (m i : ℤ)) :
    ∃ P : Profile 3 (2 * h), (∀ z, h < (P 1 z : ℕ) + 1 ↔ (P 2 z : ℕ) + 1 ≤ h) ∧
      pattern P = List.ofFn m ∧
      ∀ k : Fin T, (univ.filter (fun z => (bordaScore P z : ℤ) =
        h + g k + ∑ i ∈ univ.filter (fun i : Fin T => i ≤ k), (m i : ℤ))).card = m k := by
  classical
  -- weights and slots
  let w : Fin (2 * h) → ℤ := fun t => (((((t : ℕ) + 1) + ((κ t : ℕ) + 1) + 1) / 2 : ℕ) : ℤ)
  let sv : ((k : Fin T) × Fin (m k)) → ℤ := fun x => g x.1 + ((x.2 : ℕ) : ℤ)
  have hslot : ∀ v : ℤ, (univ.filter (fun x : (k : Fin T) × Fin (m k) => sv x = v)).card =
      (univ.filter (fun k : Fin T => g k ≤ v ∧ v < g k + m k)).card := by
    intro v
    rw [Finset.card_filter, Finset.card_filter, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : g k ≤ v ∧ v < g k + m k
    · rw [if_pos hk]
      have hj : (v - g k).toNat < m k := by omega
      have : ∀ j : Fin (m k), (g k + ((j : ℕ) : ℤ) = v) ↔ j = ⟨(v - g k).toNat, hj⟩ := by
        intro j; rw [Fin.ext_iff]; simp only; omega
      simp only [sv, this]
      rw [Finset.sum_ite_eq']; simp
    · rw [if_neg hk]
      apply Finset.sum_eq_zero
      intro j _
      have := j.2
      rw [if_neg]; simp only [sv]; omega
  have hfib : ∀ v, Fintype.card {t // w t = v} =
      Fintype.card {x : (k : Fin T) × Fin (m k) // sv x = v} := by
    intro v
    rw [Fintype.card_subtype, Fintype.card_subtype, hslot v]
    exact hi v
  let φ : Fin (2 * h) ≃ ((k : Fin T) × Fin (m k)) :=
    Equiv.ofFiberEquiv (fun v => Fintype.equivOfCardEq (hfib v))
  have hφ : ∀ t, sv (φ t) = w t := fun t => Equiv.ofFiberEquiv_map _ t
  -- voter 1: positions inside the level blocks, reversed
  let E : ((k : Fin T) × Fin (m k)) ≃ Fin (2 * h) :=
    (Equiv.sigmaCongrRight (fun k => Fin.revPerm)).trans (finSigmaFinEquiv.trans (finCongr hsum))
  have hE : ∀ x : (k : Fin T) × Fin (m k), ((E x : Fin (2 * h)) : ℕ) + 1 + (x.2 : ℕ) =
      ∑ i ∈ univ.filter (fun i : Fin T => i.val ≤ x.1.val), m i := by
    intro x
    simp only [E, Equiv.trans_apply, finCongr_apply, Fin.val_cast, Equiv.sigmaCongrRight_apply,
      Fin.revPerm_apply, finSigmaFinEquiv_apply, Fin.val_rev]
    rw [prefix_eq, le_split]
    have := x.2.2
    omega
  -- voters 2 and 3
  have b2_lt : ∀ t : Fin (2 * h), b2f h t < 2 * h := by
    intro t; have := t.2; unfold b2f; split_ifs <;> omega
  have b3_lt : ∀ t : Fin (2 * h), b3f h t (κ t) < 2 * h := by
    intro t
    have := (κ t).2
    have hp := hκ t
    obtain ⟨r, hr⟩ := hp
    unfold b3f; split_ifs <;> omega
  have b2_inj : Function.Injective (fun t : Fin (2 * h) => (⟨b2f h t, b2_lt t⟩ : Fin (2 * h))) := by
    intro a b hab
    have := congrArg Fin.val hab
    simp only [b2f] at this
    apply Fin.ext
    have ha := a.2; have hb := b.2
    split_ifs at this <;> omega
  have b3_inj : Function.Injective
      (fun t : Fin (2 * h) => (⟨b3f h t (κ t), b3_lt t⟩ : Fin (2 * h))) := by
    intro a b hab
    have := congrArg Fin.val hab
    simp only [b3f] at this
    have ha := (κ a).2; have hb := (κ b).2
    obtain ⟨r, hr⟩ := hκ a
    obtain ⟨s, hs⟩ := hκ b
    have : (κ a : ℕ) = κ b := by split_ifs at this <;> omega
    exact κ.injective (Fin.ext this)
  let P : Profile 3 (2 * h) := ![φ.trans E,
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp b2_inj),
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp b3_inj)]
  -- the score of every alternative
  let M : Fin T → ℤ := fun k => ∑ i ∈ univ.filter (fun i : Fin T => i.val ≤ k.val), (m i : ℤ)
  let s : Fin T → ℤ := fun k => h + g k + M k
  have hscore : ∀ z, (bordaScore P z : ℤ) = s (φ z).1 := by
    intro z
    simp only [bordaScore, Fin.sum_univ_three, P, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Equiv.trans_apply,
      Equiv.ofBijective_apply]
    have h1 := hE (φ z)
    have h2 := hφ z
    simp only [sv, w] at h2
    simp only [s, M]
    rw [← Nat.cast_sum, ← h1]
    obtain ⟨r, hr⟩ := hκ z
    have hz := z.2
    simp only [b2f, b3f]
    split_ifs <;> push_cast <;> omega
  have step : ∀ (k : ℕ) (hk : k + 1 < T), s ⟨k, by omega⟩ < s ⟨k + 1, hk⟩ := by
    intro k hk
    show (h : ℤ) + g ⟨k, by omega⟩ + ∑ i ∈ univ.filter (fun i : Fin T => i.val ≤ k), (m i : ℤ) <
      (h : ℤ) + g ⟨k + 1, hk⟩ + ∑ i ∈ univ.filter (fun i : Fin T => i.val ≤ k + 1), (m i : ℤ)
    linarith [hii k hk]
  have chain : ∀ d a (ha : a + d + 1 < T), s ⟨a, by omega⟩ < s ⟨a + d + 1, ha⟩ := by
    intro d
    induction d with
    | zero => intro a ha; exact step a ha
    | succ d ih =>
      intro a ha
      exact lt_trans (ih a (by omega)) (step (a + d + 1) ha)
  have hsmono : StrictMono s := by
    intro a b hab
    rw [Fin.lt_def] at hab
    have := chain (b.val - a.val - 1) a.val (by omega)
    have e1 : (⟨a.val, by omega⟩ : Fin T) = a := Fin.ext rfl
    have e2 : (⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ : Fin T) = b := Fin.ext (by simp; omega)
    rwa [e1, e2] at this
  -- each level is nonempty, so `s ≥ 0`, and the class of `s k` is the `k`-th block
  have hfiber : ∀ k, (univ.filter (fun z : Fin (2 * h) => (φ z).1 = k)).card = m k := by
    intro k
    rw [← Finset.card_map φ.toEmbedding]
    have : (univ.filter (fun z : Fin (2 * h) => (φ z).1 = k)).map φ.toEmbedding =
        univ.filter (fun x : (k : Fin T) × Fin (m k) => x.1 = k) := by
      ext x
      simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hx; exact ⟨φ.symm x, by simpa using hx, by simp⟩
    rw [this, Finset.card_filter, Fintype.sum_sigma]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have hclass : ∀ k (v : ℤ), v = s k →
      (univ.filter (fun z : Fin (2 * h) => (bordaScore P z : ℤ) = v)).card = m k := by
    intro k v hv
    rw [← hfiber k]
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and, hscore, hv]
    exact hsmono.injective.eq_iff
  refine ⟨P, ?_, ?_, ?_⟩
  · intro z
    simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Equiv.ofBijective_apply]
    obtain ⟨r, hr⟩ := hκ z
    have hz := z.2
    have hk := (κ z).2
    simp only [b2f, b3f]
    split_ifs <;> omega
  · -- the pattern
    have hs0 : ∀ k, 0 ≤ s k := by
      intro k
      have := hscore (φ.symm ⟨k, ⟨0, hpos k⟩⟩)
      simp only [Equiv.apply_symm_apply] at this
      rw [← this]; positivity
    let sN : Fin T → ℕ := fun k => (s k).toNat
    have hsN : ∀ z, bordaScore P z = sN (φ z).1 := by
      intro z
      have := hscore z
      simp only [sN]; omega
    have hsNmono : StrictMono sN := by
      intro a b hab
      have := hsmono hab
      have := hs0 a
      simp only [sN]; omega
    have himg : univ.image (bordaScore P) = univ.map ⟨sN, hsNmono.injective⟩ := by
      ext v
      simp only [mem_image, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk, hsN]
      constructor
      · rintro ⟨z, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨k, rfl⟩; exact ⟨φ.symm ⟨k, ⟨0, hpos k⟩⟩, by simp⟩
    unfold pattern
    rw [himg, ← (show StrictMonoOn (⟨sN, hsNmono.injective⟩ : Fin T ↪ ℕ) ↑(univ : Finset (Fin T))
      from hsNmono.strictMonoOn _).map_finsetSort, Fin.sort_univ, List.map_map,
      List.ofFn_eq_map]
    apply List.map_congr_left
    intro k _
    show (univ.filter (fun z => bordaScore P z = sN k)).card = m k
    rw [← hclass k (s k) rfl]
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and]
    have := hs0 k
    constructor <;> intro hz <;> simp only [sN] at * <;> omega
  · intro k
    apply hclass k
    simp only [s, M]
    congr 1
