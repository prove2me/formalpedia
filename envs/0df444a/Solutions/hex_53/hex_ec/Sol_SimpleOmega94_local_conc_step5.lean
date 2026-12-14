-- Prove2me | solution 1 for SimpleOmega94.local_conc_step5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T18:23:25.115814+00:00
-- url     : https://prove2.me/submissions/7081e5dc-1782-4b34-b44e-fdb7700f7773

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Theorems.hex_e9.hex_c6.Thm_SimpleOmega94_cauchy_cluster_fusion
import Theorems.hex_1b.hex_b9.Thm_SimpleOmega94_local_conc_step1
import Theorems.hex_02.hex_ce.Thm_SimpleOmega94_local_conc_step3
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Sqrt

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94.LocalConcStep5

/-! ## Section 1: Twin-parity Pfaffian reindexing on a fixed site universe `Fin S` -/

private lemma cauchyKernel_skew {K : Type} [Field K] (z w : K) (m n : ℕ) :
    cauchyKernel w z n m = - cauchyKernel z w m n := by
  unfold cauchyKernel
  by_cases h : z = w
  · simp [h]
  · have h' : w ≠ z := Ne.symm h
    rw [if_neg h', if_neg h]
    have hch : Nat.choose (n + m) n = Nat.choose (m + n) m := by
      rw [Nat.add_comm n m, Nat.choose_symm_add]
    have hsub : (w - z)⁻¹ = - (z - w)⁻¹ := by
      rw [show w - z = -(z - w) by ring, inv_neg]
    rw [hch, hsub, neg_pow (z - w)⁻¹ (n + m + 1), Nat.add_comm n m]
    have hpow : (-1 : K) ^ n * (-1 : K) ^ (m + n + 1) = - ((-1 : K) ^ m) := by
      rw [← pow_add, show n + (m + n + 1) = m + 1 + 2 * n by omega, pow_add, pow_mul]
      simp [pow_add]
    calc (-1 : K) ^ n * (Nat.choose (m + n) m : K) * ((-1 : K) ^ (m + n + 1) * (z - w)⁻¹ ^ (m + n + 1))
        = ((-1 : K) ^ n * (-1 : K) ^ (m + n + 1)) * (Nat.choose (m + n) m : K) * (z - w)⁻¹ ^ (m + n + 1) := by ring
      _ = (- ((-1 : K) ^ m)) * (Nat.choose (m + n) m : K) * (z - w)⁻¹ ^ (m + n + 1) := by rw [hpow]
      _ = -((-1 : K) ^ m * (Nat.choose (m + n) m : K) * (z - w)⁻¹ ^ (m + n + 1)) := by ring

private lemma cauchyPairEntry_skew {K : Type} [Field K] {k : ℕ} (z : Fin k → K)
    (a b : Fin k × ℕ) : cauchyPairEntry z b a = - cauchyPairEntry z a b := by
  unfold cauchyPairEntry
  by_cases h : a.1 = b.1
  · simp [h]
  · rw [if_neg (Ne.symm h), if_neg h, cauchyKernel_skew]

private lemma pfaffianList_map_pullback {α β R : Type} [CommRing R]
    (M₁ : α → α → R) (M₂ : β → β → R) (f : α → β)
    (hM : ∀ x y, M₂ (f x) (f y) = M₁ x y) :
    ∀ l : List α, pfaffianList M₂ (l.map f) = pfaffianList M₁ l := by
  intro l
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    match l with
    | [] => simp [pfaffianList]
    | [_] => simp [pfaffianList]
    | a :: b :: rest =>
      simp only [List.map_cons, pfaffianList]
      let tail := b :: rest
      have hlen_map : (tail.map f).length = tail.length := List.length_map _
      refine Finset.sum_equiv (Fin.castOrderIso hlen_map).toEquiv (by simp) fun j _ => ?_
      have hget : (tail.map f).get j = f (tail.get (Fin.cast hlen_map j)) := by
        simp [List.get_eq_getElem]
      have herase : (tail.map f).eraseIdx j.1 = (tail.eraseIdx j.1).map f :=
        List.eraseIdx_map f tail j.1
      change (-1 : R) ^ j.1 * M₂ (f a) ((tail.map f).get j) * pfaffianList M₂ ((tail.map f).eraseIdx j.1) = _
      rw [hget, hM, herase]
      have hj : j.1 < tail.length := hlen_map ▸ j.2
      have hsub : (tail.eraseIdx j.1).length < n := by
        rw [List.length_eraseIdx, if_pos hj, ← hlen]; simp [tail]
      rw [ih _ hsub (tail.eraseIdx j.1) rfl]
      rfl

private lemma pfaffianList_swap_adj {α R : Type} [CommRing R]
    (M : α → α → R) (hskew : ∀ x y, M y x = - M x y) (A : List α) (b c : α) (D : List α) :
    pfaffianList M (A ++ b :: c :: D) = - pfaffianList M (A ++ c :: b :: D) := by
  let l1 := A ++ b :: c :: D
  let l2 := A ++ c :: b :: D
  have hlen : l1.length = l2.length := by simp [l1, l2]
  let idx0 : Fin l2.length := ⟨A.length, by simp [l2]⟩
  let idx1 : Fin l2.length := ⟨A.length + 1, by simp [l2]⟩
  have hne : idx0 ≠ idx1 := fun h => by have := congrArg Fin.val h; dsimp [idx0, idx1] at this; omega
  let σ : Equiv.Perm (Fin l2.length) := Equiv.swap idx0 idx1
  have hl1 : l1 = List.ofFn (fun i : Fin l2.length => l2.get (σ i)) := by
    refine List.ext_get (by simp [l1, l2]; omega) fun k hk1 hk2 => ?_
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    have hk2' : k < l2.length := by simpa [l1, l2] using hk1
    by_cases hlt : k < A.length
    · have hne0 : (⟨k, hk2'⟩ : Fin l2.length) ≠ idx0 := fun h => by
        have := congrArg Fin.val h; dsimp [idx0] at this; omega
      have hne1 : (⟨k, hk2'⟩ : Fin l2.length) ≠ idx1 := fun h => by
        have := congrArg Fin.val h; dsimp [idx1] at this; omega
      have hσ : σ ⟨k, hk2'⟩ = ⟨k, hk2'⟩ := Equiv.swap_apply_of_ne_of_ne hne0 hne1
      rw [hσ]
      simp [l1, l2, List.getElem_append_left hlt]
    · by_cases heq0 : k = A.length
      · subst heq0
        have hσ : σ ⟨A.length, hk2'⟩ = idx1 := Equiv.swap_apply_left idx0 idx1
        rw [hσ]
        simp [l1, l2, idx1, List.getElem_append_right (Nat.le_refl _)]
      · by_cases heq1 : k = A.length + 1
        · subst heq1
          have hσ : σ ⟨A.length + 1, hk2'⟩ = idx0 := Equiv.swap_apply_right idx0 idx1
          rw [hσ]
          simp [l1, l2, idx0, List.getElem_append_right (Nat.le_succ _)]
        · have hne0 : (⟨k, hk2'⟩ : Fin l2.length) ≠ idx0 := fun h =>
            heq0 (congrArg Fin.val h)
          have hne1 : (⟨k, hk2'⟩ : Fin l2.length) ≠ idx1 := fun h =>
            heq1 (congrArg Fin.val h)
          have hσ : σ ⟨k, hk2'⟩ = ⟨k, hk2'⟩ := Equiv.swap_apply_of_ne_of_ne hne0 hne1
          rw [hσ]
          have hge : A.length + 2 ≤ k := by omega
          simp only [l1, l2, List.getElem_append_right (by omega : A.length ≤ k)]
          have htail : ∀ (n : ℕ) (hn1 : n < (b :: c :: D).length) (hn2 : n < (c :: b :: D).length),
              2 ≤ n → (b :: c :: D)[n] = (c :: b :: D)[n] := by
            rintro (_ | _ | r) _ _ h
            · omega
            · omega
            · rfl
          exact htail (k - A.length) (by simp [l1] at hk1 ⊢; omega) (by simp [l2] at hk2' ⊢; omega) (by omega)
  have hl2 : l2 = List.ofFn (fun i : Fin l2.length => l2.get i) := (List.ofFn_get l2).symm
  change pfaffianList M l1 = - pfaffianList M l2
  rw [hl1]
  have hperm := local_conc_step1.2.2.2.2.2.2 M hskew (fun i : Fin l2.length => l2.get i) σ
  change pfaffianList M (List.ofFn (fun i : Fin l2.length => l2.get (σ i))) = _ at hperm
  rw [hperm, ← hl2, Equiv.Perm.sign_swap hne]
  simp

private lemma pfaffianList_swap_elem_list {α R : Type} [CommRing R]
    (M : α → α → R) (hskew : ∀ x y, M y x = - M x y) (A : List α) (b : α) :
    ∀ (C D : List α),
      pfaffianList M (A ++ b :: C ++ D) =
        (-1 : R) ^ C.length * pfaffianList M (A ++ C ++ b :: D) := by
  intro C
  induction C generalizing A with
  | nil => intro D; simp
  | cons c rest ih =>
    intro D
    have h1 : A ++ b :: (c :: rest) ++ D = A ++ b :: c :: (rest ++ D) := by simp
    have h2 : A ++ c :: b :: (rest ++ D) = (A ++ [c]) ++ b :: rest ++ D := by simp
    have h3 : (A ++ [c]) ++ rest ++ b :: D = A ++ (c :: rest) ++ b :: D := by simp
    rw [h1, pfaffianList_swap_adj M hskew A b c (rest ++ D), h2, ih (A ++ [c]) D, h3]
    simp only [List.length_cons, pow_succ]
    ring

private lemma pfaffianList_swap_middle {α R : Type} [CommRing R]
    (M : α → α → R) (hskew : ∀ x y, M y x = - M x y) :
    ∀ (B A C D : List α),
      pfaffianList M (A ++ B ++ C ++ D) =
        (-1 : R) ^ (B.length * C.length) * pfaffianList M (A ++ C ++ B ++ D) := by
  intro B
  induction B with
  | nil => intro A C D; simp
  | cons b rest ih =>
    intro A C D
    have h1 : A ++ (b :: rest) ++ C ++ D = (A ++ [b]) ++ rest ++ C ++ D := by simp
    have h2 : (A ++ [b]) ++ C ++ rest ++ D = A ++ b :: C ++ (rest ++ D) := by simp
    have h3 : A ++ C ++ b :: (rest ++ D) = A ++ C ++ (b :: rest) ++ D := by simp
    rw [h1, ih (A ++ [b]) C D, h2, pfaffianList_swap_elem_list M hskew A b C (rest ++ D), h3]
    simp only [List.length_cons]
    rw [show (rest.length + 1) * C.length = rest.length * C.length + C.length by ring, pow_add]
    ring

private lemma pfaffianList_flatMap_perm_aux {α β R : Type} [CommRing R]
    (M : β → β → R) (hskew : ∀ x y, M y x = - M x y)
    (f₁ f₂ : α → List β) (hpar : ∀ a, (f₁ a).length % 2 = (f₂ a).length % 2) :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → ∀ (A₁ A₂ : List β),
      pfaffianList M (A₁ ++ l₁.flatMap f₁) * pfaffianList M (A₂ ++ l₁.flatMap f₂) =
      pfaffianList M (A₁ ++ l₂.flatMap f₁) * pfaffianList M (A₂ ++ l₂.flatMap f₂) := by
  intro l₁ l₂ hp
  induction hp with
  | nil => intro A₁ A₂; rfl
  | cons x _ ih =>
    intro A₁ A₂
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact ih (A₁ ++ f₁ x) (A₂ ++ f₂ x)
  | swap x y l =>
    intro A₁ A₂
    simp only [List.flatMap_cons]
    have ha1 : A₁ ++ (f₁ y ++ (f₁ x ++ l.flatMap f₁)) = A₁ ++ f₁ y ++ f₁ x ++ l.flatMap f₁ := by simp
    have ha2 : A₂ ++ (f₂ y ++ (f₂ x ++ l.flatMap f₂)) = A₂ ++ f₂ y ++ f₂ x ++ l.flatMap f₂ := by simp
    have hb1 : A₁ ++ (f₁ x ++ (f₁ y ++ l.flatMap f₁)) = A₁ ++ f₁ x ++ f₁ y ++ l.flatMap f₁ := by simp
    have hb2 : A₂ ++ (f₂ x ++ (f₂ y ++ l.flatMap f₂)) = A₂ ++ f₂ x ++ f₂ y ++ l.flatMap f₂ := by simp
    rw [ha1, ha2, hb1, hb2,
        pfaffianList_swap_middle M hskew (f₁ y) A₁ (f₁ x) (l.flatMap f₁),
        pfaffianList_swap_middle M hskew (f₂ y) A₂ (f₂ x) (l.flatMap f₂)]
    have hev : Even ((f₁ y).length * (f₁ x).length + (f₂ y).length * (f₂ x).length) := by
      rw [Nat.even_iff]
      have h1 := hpar y; have h2 := hpar x
      have hm : ((f₁ y).length * (f₁ x).length) % 2 = ((f₂ y).length * (f₂ x).length) % 2 := by
        rw [Nat.mul_mod, h1, h2, ← Nat.mul_mod]
      omega
    have hneg : (-1 : R) ^ ((f₁ y).length * (f₁ x).length) * (-1 : R) ^ ((f₂ y).length * (f₂ x).length) = 1 := by
      rw [← pow_add]; exact hev.neg_one_pow
    calc ((-1 : R) ^ ((f₁ y).length * (f₁ x).length) * pfaffianList M (A₁ ++ f₁ x ++ f₁ y ++ l.flatMap f₁)) *
         ((-1 : R) ^ ((f₂ y).length * (f₂ x).length) * pfaffianList M (A₂ ++ f₂ x ++ f₂ y ++ l.flatMap f₂))
        = ((-1 : R) ^ ((f₁ y).length * (f₁ x).length) * (-1 : R) ^ ((f₂ y).length * (f₂ x).length)) *
          (pfaffianList M (A₁ ++ f₁ x ++ f₁ y ++ l.flatMap f₁) * pfaffianList M (A₂ ++ f₂ x ++ f₂ y ++ l.flatMap f₂)) := by ring
      _ = pfaffianList M (A₁ ++ f₁ x ++ f₁ y ++ l.flatMap f₁) * pfaffianList M (A₂ ++ f₂ x ++ f₂ y ++ l.flatMap f₂) := by
          rw [hneg, one_mul]
  | trans _ _ ih₁ ih₂ =>
    intro A₁ A₂; exact (ih₁ A₁ A₂).trans (ih₂ A₁ A₂)

private lemma finset_sum_odd_mod_two (s : Finset ℕ) :
    (∑ i ∈ s, (2 * i + 1)) % 2 = s.card % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    omega

private lemma flatMap_filter_nonempty {α β : Type} (p : α → Bool) (f : α → List β)
    (h0 : ∀ a, p a = false → f a = []) :
    ∀ l : List α, (l.filter p).flatMap f = l.flatMap f := by
  intro l
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, List.flatMap_cons]
    cases hp : p a
    · simp [h0 a hp, ih]
    · simp [ih]

private lemma prod_pfaffianList_reindex_twin {K : Type} [Field K] {S m R : ℕ}
    (z : Fin S → K) (φ : Fin m ↪ Fin S)
    (E : Fin S → ℕ) (I : ∀ w : Fin S, StrictPartPow (2 * R) (E w))
    (hzero : ∀ w : Fin S, (∀ j : Fin m, φ j ≠ w) → E w = 0)
    (htwin : ∀ (w : Fin S) (r : Fin R),
      (∑ i ∈ (I w).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
      (∑ i ∈ (I w).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) :
    (∏ sp : Fin (2 * R),
      pfaffianList (cauchyPairEntry z)
        (cauchyVerts (m := fun w => ∑ i ∈ (I w).1 sp, (2 * i + 1))
          (fun w => ⟨(I w).1 sp, rfl⟩))) =
    (∏ sp : Fin (2 * R),
      pfaffianList (cauchyPairEntry (z ∘ φ))
        (cauchyVerts (m := fun j => ∑ i ∈ (I (φ j)).1 sp, (2 * i + 1))
          (fun j => ⟨(I (φ j)).1 sp, rfl⟩))) := by
  let e2 : Fin R × Fin 2 ≃ Fin (2 * R) :=
    { toFun := fun ⟨r, p⟩ => ⟨2 * r.1 + p.1, by omega⟩
      invFun := fun sp => (⟨sp.1 / 2, by omega⟩, ⟨sp.1 % 2, by omega⟩)
      left_inv := fun ⟨r, p⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv := fun sp => Fin.ext (by dsimp; omega) }
  rw [← Equiv.prod_comp e2, ← Equiv.prod_comp e2, Fintype.prod_prod_type, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  have hpull : ∀ sp : Fin (2 * R),
      pfaffianList (cauchyPairEntry (z ∘ φ))
        (cauchyVerts (m := fun j => ∑ i ∈ (I (φ j)).1 sp, (2 * i + 1))
          (fun j => ⟨(I (φ j)).1 sp, rfl⟩)) =
      pfaffianList (cauchyPairEntry z)
        (((List.finRange m).map φ).flatMap fun w =>
          (((I w).1 sp).sort (· ≤ ·)).map fun g => (w, g)) := by
    intro sp
    have hmap : (((List.finRange m).map φ).flatMap fun w =>
          (((I w).1 sp).sort (· ≤ ·)).map fun g => (w, g)) =
        (cauchyVerts (m := fun j => ∑ i ∈ (I (φ j)).1 sp, (2 * i + 1))
          (fun j => ⟨(I (φ j)).1 sp, rfl⟩)).map (fun p => (φ p.1, p.2)) := by
      unfold cauchyVerts
      rw [List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun j _ => ?_
      simp [List.map_map]
    rw [hmap]
    refine (pfaffianList_map_pullback (cauchyPairEntry (z ∘ φ)) (cauchyPairEntry z)
      (fun p => (φ p.1, p.2)) (fun x y => ?_) _).symm
    unfold cauchyPairEntry
    simp [φ.injective.eq_iff]
  rw [hpull, hpull]
  let inImg : Fin S → Bool := fun w => decide (∃ j : Fin m, φ j = w)
  have hfilt : ∀ sp : Fin (2 * R),
      cauchyVerts (m := fun w => ∑ i ∈ (I w).1 sp, (2 * i + 1)) (fun w => ⟨(I w).1 sp, rfl⟩) =
      ((List.finRange S).filter inImg).flatMap fun w =>
        (((I w).1 sp).sort (· ≤ ·)).map fun g => (w, g) := by
    intro sp
    unfold cauchyVerts
    symm
    refine flatMap_filter_nonempty inImg _ (fun w hw => ?_) (List.finRange S)
    have hnot : ∀ j : Fin m, φ j ≠ w := by
      intro j hj; have : inImg w = true := by simp [inImg]; exact ⟨j, hj⟩
      rw [hw] at this; exact Bool.false_ne_true this
    have hE0 : E w = 0 := hzero w hnot
    have hsum0 : (∑ i ∈ (I w).1 sp, (2 * i + 1)) = 0 := by
      have hle : (∑ i ∈ (I w).1 sp, (2 * i + 1)) ≤ ∑ t : Fin (2 * R), ∑ i ∈ (I w).1 t, (2 * i + 1) :=
        Finset.single_le_sum (f := fun t => ∑ i ∈ (I w).1 t, (2 * i + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp)
      rw [(I w).2] at hle; omega
    have hempty : (I w).1 sp = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have := Finset.single_le_sum (f := fun i => 2 * i + 1) (fun _ _ => Nat.zero_le _) hx
      omega
    simp [hempty]
  rw [hfilt, hfilt]
  have hperm : ((List.finRange S).filter inImg).Perm ((List.finRange m).map φ) := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange S).filter _)
      ((List.nodup_finRange m).map φ.injective)).mpr fun w => ?_
    simp [inImg, List.mem_finRange]
  have hpar : ∀ w : Fin S,
      ((((I w).1 (e2 (r, 0))).sort (· ≤ ·)).map fun g => (w, g)).length % 2 =
      ((((I w).1 (e2 (r, 1))).sort (· ≤ ·)).map fun g => (w, g)).length % 2 := fun w => by
    simp only [List.length_map, Finset.length_sort, ← finset_sum_odd_mod_two]
    have h0 : e2 (r, 0) = ⟨2 * r.1, by omega⟩ := Fin.ext (by simp [e2])
    have h1 : e2 (r, 1) = ⟨2 * r.1 + 1, by omega⟩ := Fin.ext (by simp [e2])
    rw [h0, h1]
    exact htwin w r
  have hmain := pfaffianList_flatMap_perm_aux (cauchyPairEntry z) (cauchyPairEntry_skew z)
    (fun w => (((I w).1 (e2 (r, 0))).sort (· ≤ ·)).map fun g => (w, g))
    (fun w => (((I w).1 (e2 (r, 1))).sort (· ≤ ·)).map fun g => (w, g))
    hpar hperm [] []
  simpa using hmain

/-! ## Section 2: Part (5a) — Fixed-universe `Fin S` coupled `(A, B)` Frobenius departure motion -/

private lemma part5a_departure :
    let twoPt := Classical.choose cauchy_cluster_fusion
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
      (e_P S : ℕ) (ζ : Fin S → K) (_hζ : Function.Injective ζ)
      (active : Finset (Fin S)) (v o_c : Fin S)
      (_hv : v ∈ active) (_ho : o_c ∈ active) (_hvo : v ≠ o_c)
      (seams : Finset (Fin S)) (_hseams_sub : seams ⊆ active)
      (_ho_seams : o_c ∉ seams) (_hv_seams : v ∉ seams)
      (L_cut : ℕ) (_hL : 1 ≤ L_cut),
      let P : ℕ := p ^ e_P
      let active' : Finset (Fin S) := active.erase v
      let J_max : Fin S → ℤ := fun u =>
        if u = o_c then (seams.card * (L_cut - 1) : ℤ)
        else if u ∈ seams then -(L_cut : ℤ) else -1
      ∃ w_res : Fin S → ℤ → K,
        ∀ (R R' : ℕ) (E_A E_B : Fin S → ℕ)
          (I_A : ∀ u : Fin S, StrictPartPow (2 * R) (E_A u))
          (I_B : ∀ u : Fin S, StrictPartPow (2 * R') (E_B u)),
          (∀ u : Fin S, u ∉ active → E_A u = 0 ∧ E_B u = 0) →
          (∀ (u : Fin S) (r : Fin R),
            (∑ i ∈ (I_A u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ (I_A u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          (∀ (u : Fin S) (r : Fin R'),
            (∑ i ∈ (I_B u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ (I_B u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          (∏ sp : Fin (2 * R),
            pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
              (cauchyVerts (m := fun w => ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                (fun w => ⟨(I_A w).1 sp, rfl⟩))) *
          (∏ sp' : Fin (2 * R'),
            pfaffianList (cauchyPairEntry ζ)
              (cauchyVerts (m := fun w => ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                (fun w => ⟨(I_B w).1 sp', rfl⟩))) =
          ∑ u ∈ active',
            let B_cap : ℕ := Int.toNat ((P * (E_A u + E_A v) + E_B u + E_B v : ℤ) + 2 * J_max u)
            ∑ E'_A : Fin (B_cap / P + 1),
              ∑ E'_B : Fin (B_cap + 1),
                if (P * E'_A.1 + E'_B.1 : ℤ) ≤
                      (P * (E_A u + E_A v) + E_B u + E_B v : ℤ) + 2 * J_max u ∧
                   (P * E'_A.1 + E'_B.1) % 2 = (P * (E_A u + E_A v) + E_B u + E_B v) % 2 then
                  w_res u (((P * E'_A.1 + E'_B.1 : ℤ) -
                    (P * (E_A u + E_A v) + E_B u + E_B v : ℤ)) / 2) *
                  (∑ F_A : StrictPartPow (2 * R) E'_A.1,
                    if ∀ r : Fin R,
                        (∑ i ∈ F_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                        (∑ i ∈ F_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                      (∏ sp : Fin (2 * R),
                        (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1))
                          (∑ i ∈ (I_A v).1 sp, (2 * i + 1))
                          (∑ i ∈ (I_A u).1 sp, (2 * i + 1))
                          ⟨(I_A u).1 sp, rfl⟩ ⟨(I_A v).1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                      (∏ sp : Fin (2 * R),
                        pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
                          (cauchyVerts
                            (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                              else if w = v then 0 else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                            (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩
                              else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                              else ⟨(I_A w).1 sp, by simp [hw, hv']⟩)))
                    else 0) *
                  (∑ F_B : StrictPartPow (2 * R') E'_B.1,
                    if ∀ r : Fin R',
                        (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                        (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                      (∏ sp' : Fin (2 * R'),
                        (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
                          (∑ i ∈ (I_B v).1 sp', (2 * i + 1))
                          (∑ i ∈ (I_B u).1 sp', (2 * i + 1))
                          ⟨(I_B u).1 sp', rfl⟩ ⟨(I_B v).1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
                      (∏ sp' : Fin (2 * R'),
                        pfaffianList (cauchyPairEntry ζ)
                          (cauchyVerts
                            (m := fun w => if w = u then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                              else if w = v then 0 else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                            (fun w => if hw : w = u then ⟨F_B.1 sp', by simp [hw]⟩
                              else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                              else ⟨(I_B w).1 sp', by simp [hw, hv']⟩)))
                    else 0)
                else 0 := by
  intro twoPt p _ K _ _ e_P S ζ hζ active v o_c hv ho hvo seams hseams_sub ho_seams hv_seams L_cut hL P active' J_max
  let m := active'.card
  let eAct : Fin m ≃o active' := active'.orderIsoOfFin rfl
  let φ' : Fin m ↪ Fin S := ⟨fun i => (eAct i).1, fun _ _ h => eAct.injective (Subtype.ext h)⟩
  let φ : Fin (m + 1) ↪ Fin S :=
    ⟨Fin.snoc (fun i => φ' i) v, by
      intro a b hab
      cases a using Fin.lastCases with
      | last =>
        cases b using Fin.lastCases with
        | last => rfl
        | cast j =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
          have hmem := (eAct j).2
          have hj : (eAct j).1 = v := hab.symm
          rw [hj] at hmem
          exact (Finset.notMem_erase v active hmem).elim
      | cast i =>
        cases b using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
          have hmem := (eAct i).2
          have hi : (eAct i).1 = v := hab
          rw [hi] at hmem
          exact (Finset.notMem_erase v active hmem).elim
        | cast j =>
          simp only [Fin.snoc_castSucc] at hab
          exact congrArg Fin.castSucc (φ'.injective hab)⟩
  let ζ_m : Fin m → K := fun i => ζ (φ' i)
  have hζ_m : Function.Injective ζ_m := fun _ _ h => φ'.injective (hζ h)
  have hζv : ∀ i : Fin m, ζ_m i ≠ ζ v := fun i h => by
    have h1 : (eAct i).1 = v := hζ h
    have hmem := (eAct i).2
    rw [h1] at hmem
    exact Finset.notMem_erase v active hmem
  have ho_mem : o_c ∈ active' := Finset.mem_erase.mpr ⟨Ne.symm hvo, ho⟩
  let o_m : Fin m := eAct.symm ⟨o_c, ho_mem⟩
  let seams_m : Finset (Fin m) := Finset.univ.filter fun i => φ' i ∈ seams
  have hseams_card : seams_m.card = seams.card := by
    refine Finset.card_bij (fun i _ => φ' i) (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h => φ'.injective h) (fun s hs => ?_)
    have hs_act : s ∈ active' := Finset.mem_erase.mpr ⟨fun h => hv_seams (h ▸ hs), hseams_sub hs⟩
    refine ⟨eAct.symm ⟨s, hs_act⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · show (eAct (eAct.symm ⟨s, hs_act⟩)).1 ∈ seams; simpa using hs
    · show (eAct (eAct.symm ⟨s, hs_act⟩)).1 = s; simp
  have ho_seams_m : o_m ∉ seams_m := by
    intro h; have h1 := (Finset.mem_filter.mp h).2
    have h2 : φ' o_m = o_c := congrArg Subtype.val (eAct.apply_symm_apply ⟨o_c, ho_mem⟩)
    rw [h2] at h1; exact ho_seams h1
  obtain ⟨w_res_m, hw_res_m⟩ := local_conc_step3.2.2.1 p K e_P m ζ_m hζ_m (ζ v) hζv o_m seams_m ho_seams_m L_cut hL
  refine ⟨fun u j => if hu : u ∈ active' then w_res_m (eAct.symm ⟨u, hu⟩) j else 0, ?_⟩
  intro R R' E_A E_B I_A I_B hzero htwinA htwinB
  -- Reindex LHS onto `Fin (m + 1)` via `φ`!
  have hφ_last : φ (Fin.last m) = v := Fin.snoc_last (α := fun _ => Fin S) v (fun i => φ' i)
  have hφ_cast : ∀ i : Fin m, φ (Fin.castSucc i) = φ' i := fun i =>
    Fin.snoc_castSucc (α := fun _ => Fin S) v (fun i => φ' i) i
  have hzero_φ : ∀ w : Fin S, (∀ j : Fin (m + 1), φ j ≠ w) → E_A w = 0 ∧ E_B w = 0 := by
    intro w hnot
    refine hzero w (fun hw => ?_)
    by_cases hwv : w = v
    · exact hnot (Fin.last m) (hφ_last.trans hwv.symm)
    · have hw' : w ∈ active' := Finset.mem_erase.mpr ⟨hwv, hw⟩
      exact hnot (Fin.castSucc (eAct.symm ⟨w, hw'⟩)) ((hφ_cast _).trans
        (congrArg Subtype.val (eAct.apply_symm_apply ⟨w, hw'⟩)))
  have hLHS_A := prod_pfaffianList_reindex_twin (fun w => (ζ w) ^ P) φ E_A I_A
    (fun w h => (hzero_φ w h).1) htwinA
  have hLHS_B := prod_pfaffianList_reindex_twin ζ φ E_B I_B
    (fun w h => (hzero_φ w h).2) htwinB
  rw [hLHS_A, hLHS_B]
  -- Match `((fun w => (ζ w) ^ P) ∘ φ)` with `Fin.snoc (fun i => (ζ_m i) ^ P) ((ζ v) ^ P)` and apply `hw_res_m`!
  have hsnoc_A : ((fun w => (ζ w) ^ P) ∘ φ) = Fin.snoc (fun i => (ζ_m i) ^ P) ((ζ v) ^ P) := by
    funext j; cases j using Fin.lastCases with
    | last => simp [hφ_last]
    | cast i => simp [hφ_cast, ζ_m]
  have hsnoc_B : (ζ ∘ φ) = Fin.snoc ζ_m (ζ v) := by
    funext j; cases j using Fin.lastCases with
    | last => simp [hφ_last]
    | cast i => simp [hφ_cast, ζ_m]
  have hpf_A_snoc :
      (∏ sp : Fin (2 * R),
        pfaffianList (cauchyPairEntry ((fun w => (ζ w) ^ P) ∘ φ))
          (cauchyVerts (m := fun j => ∑ i ∈ (I_A (φ j)).1 sp, (2 * i + 1))
            (fun j => ⟨(I_A (φ j)).1 sp, rfl⟩))) =
      ∏ sp : Fin (2 * R),
        pfaffianList (cauchyPairEntry (Fin.snoc (fun i => (ζ_m i) ^ P) ((ζ v) ^ P)))
          (cauchyVerts
            (m := fun w => Fin.lastCases (∑ i ∈ (I_A v).1 sp, (2 * i + 1))
              (fun u => ∑ i ∈ (I_A (φ' u)).1 sp, (2 * i + 1)) w)
            (fun w => Fin.lastCases
              (motive := fun w => StrictPart (Fin.lastCases
                (∑ i ∈ (I_A v).1 sp, (2 * i + 1))
                (fun u => ∑ i ∈ (I_A (φ' u)).1 sp, (2 * i + 1)) w))
              ⟨(I_A v).1 sp, by simp⟩ (fun u => ⟨(I_A (φ' u)).1 sp, by simp⟩) w)) := by
    refine Finset.prod_congr rfl fun sp _ => ?_
    rw [hsnoc_A]; congr 1; unfold cauchyVerts
    refine List.flatMap_congr fun j _ => ?_
    have hIA_eq : ∀ u₁ u₂ : Fin S, u₁ = u₂ → (I_A u₁).1 sp = (I_A u₂).1 sp := by rintro u₁ _ rfl; rfl
    cases j using Fin.lastCases with
    | last => simp only [Fin.lastCases_last, hIA_eq _ _ hφ_last]
    | cast i => simp only [Fin.lastCases_castSucc, hIA_eq _ _ (hφ_cast i)]
  have hpf_B_snoc :
      (∏ sp' : Fin (2 * R'),
        pfaffianList (cauchyPairEntry (ζ ∘ φ))
          (cauchyVerts (m := fun j => ∑ i ∈ (I_B (φ j)).1 sp', (2 * i + 1))
            (fun j => ⟨(I_B (φ j)).1 sp', rfl⟩))) =
      ∏ sp' : Fin (2 * R'),
        pfaffianList (cauchyPairEntry (Fin.snoc ζ_m (ζ v)))
          (cauchyVerts
            (m := fun w => Fin.lastCases (∑ i ∈ (I_B v).1 sp', (2 * i + 1))
              (fun u => ∑ i ∈ (I_B (φ' u)).1 sp', (2 * i + 1)) w)
            (fun w => Fin.lastCases
              (motive := fun w => StrictPart (Fin.lastCases
                (∑ i ∈ (I_B v).1 sp', (2 * i + 1))
                (fun u => ∑ i ∈ (I_B (φ' u)).1 sp', (2 * i + 1)) w))
              ⟨(I_B v).1 sp', by simp⟩ (fun u => ⟨(I_B (φ' u)).1 sp', by simp⟩) w)) := by
    refine Finset.prod_congr rfl fun sp' _ => ?_
    rw [hsnoc_B]; congr 1; unfold cauchyVerts
    refine List.flatMap_congr fun j _ => ?_
    have hIB_eq : ∀ u₁ u₂ : Fin S, u₁ = u₂ → (I_B u₁).1 sp' = (I_B u₂).1 sp' := by rintro u₁ _ rfl; rfl
    cases j using Fin.lastCases with
    | last => simp only [Fin.lastCases_last, hIB_eq _ _ hφ_last]
    | cast i => simp only [Fin.lastCases_castSucc, hIB_eq _ _ (hφ_cast i)]
  rw [hpf_A_snoc, hpf_B_snoc]
  rw [hw_res_m R R' (fun i => E_A (φ' i)) (E_A v) (fun i => E_B (φ' i)) (E_B v)
    (fun i => I_A (φ' i)) (I_A v) (fun i => I_B (φ' i)) (I_B v)
    (fun i r => htwinA (φ' i) r) (htwinA v) (fun i r => htwinB (φ' i) r) (htwinB v)]
  -- Match `∑ i : Fin m` with `∑ u ∈ active'` via `eAct`!
  refine Finset.sum_bij (fun (i : Fin m) _ => φ' i) (fun i _ => (eAct i).2)
    (fun _ _ _ _ h => φ'.injective h)
    (fun u hu => ⟨eAct.symm ⟨u, hu⟩, Finset.mem_univ _, congrArg Subtype.val (eAct.apply_symm_apply ⟨u, hu⟩)⟩)
    (fun i _ => ?_)
  have hJ_eq : (if i = o_m then (seams_m.card * (L_cut - 1) : ℤ)
      else if i ∈ seams_m then -(L_cut : ℤ) else -1) = J_max (φ' i) := by
    dsimp only [J_max]
    have ho_iff : i = o_m ↔ φ' i = o_c := by
      constructor
      · rintro rfl; exact congrArg Subtype.val (eAct.apply_symm_apply ⟨o_c, ho_mem⟩)
      · intro h; apply eAct.injective; apply Subtype.ext
        have h' : (eAct i).1 = o_c := h
        simpa [o_m] using h'
    have hs_iff : i ∈ seams_m ↔ φ' i ∈ seams := by simp [seams_m]
    rw [hseams_card]; by_cases h1 : i = o_m
    · rw [if_pos h1, if_pos (ho_iff.mp h1)]
    · rw [if_neg h1, if_neg (mt ho_iff.mpr h1)]
      by_cases h2 : i ∈ seams_m
      · rw [if_pos h2, if_pos (hs_iff.mp h2)]
      · rw [if_neg h2, if_neg (mt hs_iff.mpr h2)]
  dsimp only
  have hB_eq : Int.toNat ((P * (E_A (φ' i) + E_A v) + E_B (φ' i) + E_B v : ℤ) +
      2 * (if i = o_m then (seams_m.card * (L_cut - 1) : ℤ) else if i ∈ seams_m then -(L_cut : ℤ) else -1)) =
      Int.toNat ((P * (E_A (φ' i) + E_A v) + E_B (φ' i) + E_B v : ℤ) + 2 * J_max (φ' i)) := by rw [hJ_eq]
  have hBA_eq : Int.toNat ((P * (E_A (φ' i) + E_A v) + E_B (φ' i) + E_B v : ℤ) +
      2 * (if i = o_m then (seams_m.card * (L_cut - 1) : ℤ) else if i ∈ seams_m then -(L_cut : ℤ) else -1)) / P + 1 =
      Int.toNat ((P * (E_A (φ' i) + E_A v) + E_B (φ' i) + E_B v : ℤ) + 2 * J_max (φ' i)) / P + 1 := by rw [hB_eq]
  have hBB_eq : Int.toNat ((P * (E_A (φ' i) + E_A v) + E_B (φ' i) + E_B v : ℤ) +
      2 * (if i = o_m then (seams_m.card * (L_cut - 1) : ℤ) else if i ∈ seams_m then -(L_cut : ℤ) else -1)) + 1 =
      Int.toNat ((P * (E_A (φ' i) + E_A v) + E_B (φ' i) + E_B v : ℤ) + 2 * J_max (φ' i)) + 1 := by rw [hB_eq]
  refine Finset.sum_equiv (Fin.castOrderIso hBA_eq).toEquiv (by simp) fun E'_A _ =>
    Finset.sum_equiv (Fin.castOrderIso hBB_eq).toEquiv (by simp) fun E'_B _ => ?_
  have hcA : ((Fin.castOrderIso hBA_eq).toEquiv E'_A).1 = E'_A.1 := rfl
  have hcB : ((Fin.castOrderIso hBB_eq).toEquiv E'_B).1 = E'_B.1 := rfl
  simp only [hJ_eq, hcA, hcB]
  by_cases hcond : (P * E'_A.1 + E'_B.1 : ℤ) ≤
        (P * (E_A (φ' i) + E_A v) + E_B (φ' i) + E_B v : ℤ) + 2 * J_max (φ' i) ∧
      (P * E'_A.1 + E'_B.1) % 2 = (P * (E_A (φ' i) + E_A v) + E_B (φ' i) + E_B v) % 2
  · rw [if_pos hcond, if_pos hcond]
    have hw_eq : ∀ δ : ℤ, w_res_m i δ = if hu : φ' i ∈ active' then w_res_m (eAct.symm ⟨φ' i, hu⟩) δ else 0 := fun δ => by
      rw [dif_pos (show φ' i ∈ active' from (eAct i).2)]
      congr 1; exact (eAct.symm_apply_apply i).symm
    rw [hw_eq]; congr 1
    · congr 1
      refine Finset.sum_congr rfl fun F_A _ => ?_
      by_cases htwA : ∀ r : Fin R,
          (∑ x ∈ F_A.1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
          (∑ x ∈ F_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2
      · rw [if_pos htwA, if_pos htwA]; congr 1
        let E_A' : Fin S → ℕ := fun w => if w = φ' i then E'_A.1 else if w = v then 0 else E_A w
        let I_A' : ∀ w : Fin S, StrictPartPow (2 * R) (E_A' w) := fun w =>
          if hw : w = φ' i then ⟨F_A.1, by simp [E_A', hw, F_A.2]⟩
          else if hv' : w = v then ⟨fun _ => ∅, by rw [show E_A' w = 0 by simp only [E_A', if_neg hw, if_pos hv']]; simp⟩
          else ⟨(I_A w).1, by simp [E_A', hw, hv', (I_A w).2]⟩
        have hzero' : ∀ w : Fin S, (∀ j : Fin m, φ' j ≠ w) → E_A' w = 0 := by
          intro w hnot
          have hw_ne : w ≠ φ' i := Ne.symm (hnot i)
          by_cases hwv : w = v
          · simp only [E_A', if_neg hw_ne, if_pos hwv]
          · simp only [E_A', if_neg hw_ne, if_neg hwv]
            refine (hzero w fun hact => ?_).1
            have hw' : w ∈ active' := Finset.mem_erase.mpr ⟨hwv, hact⟩
            exact hnot (eAct.symm ⟨w, hw'⟩) (congrArg Subtype.val (eAct.apply_symm_apply ⟨w, hw'⟩))
        have htwin' : ∀ (w : Fin S) (r : Fin R),
            (∑ x ∈ (I_A' w).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
            (∑ x ∈ (I_A' w).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2 := fun w r => by
          dsimp only [I_A']
          by_cases hw : w = φ' i
          · rw [dif_pos hw]; exact htwA r
          · rw [dif_neg hw]
            by_cases hv' : w = v
            · rw [dif_pos hv']
            · rw [dif_neg hv']; exact htwinA w r
        have hre := prod_pfaffianList_reindex_twin (fun w => (ζ w) ^ P) φ' E_A' I_A' hzero' htwin'
        symm
        refine (Finset.prod_congr rfl fun sp _ => ?_).trans (hre.trans (Finset.prod_congr rfl fun sp _ => ?_))
        · congr 1; unfold cauchyVerts; refine List.flatMap_congr fun w _ => ?_
          dsimp only [I_A']
          by_cases hw : w = φ' i
          · rw [dif_pos hw, dif_pos hw]
          · rw [dif_neg hw, dif_neg hw]
            by_cases hv' : w = v
            · rw [dif_pos hv', dif_pos hv']
            · rw [dif_neg hv', dif_neg hv']
        · congr 1; unfold cauchyVerts; refine List.flatMap_congr fun j _ => ?_
          dsimp only [I_A']
          have hne_v : φ' j ≠ v := fun h => by
            have hm : φ' j ∈ active.erase v := (eAct j).2
            rw [h] at hm; exact Finset.notMem_erase v active hm
          by_cases hji : j = i
          · subst hji; simp
          · have hne_i : φ' j ≠ φ' i := fun h => hji (φ'.injective h)
            simp [hji, hne_i, hne_v]
      · rw [if_neg htwA, if_neg htwA]
    · refine Finset.sum_congr rfl fun F_B _ => ?_
      by_cases htwB : ∀ r : Fin R',
          (∑ x ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
          (∑ x ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2
      · rw [if_pos htwB, if_pos htwB]; congr 1
        let E_B' : Fin S → ℕ := fun w => if w = φ' i then E'_B.1 else if w = v then 0 else E_B w
        let I_B' : ∀ w : Fin S, StrictPartPow (2 * R') (E_B' w) := fun w =>
          if hw : w = φ' i then ⟨F_B.1, by simp [E_B', hw, F_B.2]⟩
          else if hv' : w = v then ⟨fun _ => ∅, by rw [show E_B' w = 0 by simp only [E_B', if_neg hw, if_pos hv']]; simp⟩
          else ⟨(I_B w).1, by simp [E_B', hw, hv', (I_B w).2]⟩
        have hzero' : ∀ w : Fin S, (∀ j : Fin m, φ' j ≠ w) → E_B' w = 0 := by
          intro w hnot
          have hw_ne : w ≠ φ' i := Ne.symm (hnot i)
          by_cases hwv : w = v
          · simp only [E_B', if_neg hw_ne, if_pos hwv]
          · simp only [E_B', if_neg hw_ne, if_neg hwv]
            refine (hzero w fun hact => ?_).2
            have hw' : w ∈ active' := Finset.mem_erase.mpr ⟨hwv, hact⟩
            exact hnot (eAct.symm ⟨w, hw'⟩) (congrArg Subtype.val (eAct.apply_symm_apply ⟨w, hw'⟩))
        have htwin' : ∀ (w : Fin S) (r : Fin R'),
            (∑ x ∈ (I_B' w).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
            (∑ x ∈ (I_B' w).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2 := fun w r => by
          dsimp only [I_B']
          by_cases hw : w = φ' i
          · rw [dif_pos hw]; exact htwB r
          · rw [dif_neg hw]
            by_cases hv' : w = v
            · rw [dif_pos hv']
            · rw [dif_neg hv']; exact htwinB w r
        have hre := prod_pfaffianList_reindex_twin ζ φ' E_B' I_B' hzero' htwin'
        symm
        refine (Finset.prod_congr rfl fun sp' _ => ?_).trans (hre.trans (Finset.prod_congr rfl fun sp' _ => ?_))
        · congr 1; unfold cauchyVerts; refine List.flatMap_congr fun w _ => ?_
          dsimp only [I_B']
          by_cases hw : w = φ' i
          · rw [dif_pos hw, dif_pos hw]
          · rw [dif_neg hw, dif_neg hw]
            by_cases hv' : w = v
            · rw [dif_pos hv', dif_pos hv']
            · rw [dif_neg hv', dif_neg hv']
        · congr 1; unfold cauchyVerts; refine List.flatMap_congr fun j _ => ?_
          dsimp only [I_B']
          have hne_v : φ' j ≠ v := fun h => by
            have hm : φ' j ∈ active.erase v := (eAct j).2
            rw [h] at hm; exact Finset.notMem_erase v active hm
          by_cases hji : j = i
          · subst hji; simp
          · have hne_i : φ' j ≠ φ' i := fun h => hji (φ'.injective h)
            simp [hji, hne_i, hne_v]
      · rw [if_neg htwB, if_neg htwB]
  · rw [if_neg hcond, if_neg hcond]

/-! ## Section 3: Part (5b) — Fixed-universe `Fin S` seam crossing + arrival motion -/

private lemma prod_twoPt_eq_zero_of_odd_sum {K : Type} [Field K] {r e1 e2 e3 : ℕ}
    (a : StrictPartPow r e1) (b : StrictPartPow r e2) (c : StrictPartPow r e3)
    (hodd : (e1 + e2 + e3) % 2 = 1) :
    (∏ sp : Fin r,
      ((Classical.choose cauchy_cluster_fusion)
        (∑ i ∈ c.1 sp, (2 * i + 1)) (∑ i ∈ b.1 sp, (2 * i + 1)) (∑ i ∈ a.1 sp, (2 * i + 1))
        ⟨a.1 sp, rfl⟩ ⟨b.1 sp, rfl⟩ ⟨c.1 sp, rfl⟩ : K)) = 0 := by
  have hex : ∃ sp : Fin r,
      ((∑ i ∈ c.1 sp, (2 * i + 1)) + (∑ i ∈ b.1 sp, (2 * i + 1)) + (∑ i ∈ a.1 sp, (2 * i + 1))) % 2 = 1 := by
    by_contra hall
    push Not at hall
    have hev : ∀ sp : Fin r,
        ((∑ i ∈ c.1 sp, (2 * i + 1)) + (∑ i ∈ b.1 sp, (2 * i + 1)) + (∑ i ∈ a.1 sp, (2 * i + 1))) % 2 = 0 := by
      intro sp; have := hall sp; omega
    have hsum_ev : (∑ sp : Fin r,
        ((∑ i ∈ c.1 sp, (2 * i + 1)) + (∑ i ∈ b.1 sp, (2 * i + 1)) + (∑ i ∈ a.1 sp, (2 * i + 1)))) % 2 = 0 := by
      have h0 : ∀ s : Finset (Fin r),
          (∑ sp ∈ s, ((∑ i ∈ c.1 sp, (2 * i + 1)) + (∑ i ∈ b.1 sp, (2 * i + 1)) + (∑ i ∈ a.1 sp, (2 * i + 1)))) % 2 = 0 := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert sp s hsp ih => rw [Finset.sum_insert hsp]; have := hev sp; omega
      exact h0 Finset.univ
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, c.2, b.2, a.2] at hsum_ev
    omega
  obtain ⟨sp0, hsp0⟩ := hex
  refine Finset.prod_eq_zero (Finset.mem_univ sp0) ?_
  rw [local_conc_step3.2.1 _ _ _ _ _ _ hsp0]
  simp

private lemma prod_twoPt_eq_zero_of_twin_mismatch {K : Type} [Field K] {R e1 e2 e3 : ℕ}
    (a : StrictPartPow (2 * R) e1) (b : StrictPartPow (2 * R) e2) (c : StrictPartPow (2 * R) e3)
    (r : Fin R)
    (hmis : ((∑ i ∈ c.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) +
             (∑ i ∈ b.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) +
             (∑ i ∈ a.1 ⟨2 * r.1, by omega⟩, (2 * i + 1))) % 2 ≠
            ((∑ i ∈ c.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) +
             (∑ i ∈ b.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) +
             (∑ i ∈ a.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1))) % 2) :
    (∏ sp : Fin (2 * R),
      ((Classical.choose cauchy_cluster_fusion)
        (∑ i ∈ c.1 sp, (2 * i + 1)) (∑ i ∈ b.1 sp, (2 * i + 1)) (∑ i ∈ a.1 sp, (2 * i + 1))
        ⟨a.1 sp, rfl⟩ ⟨b.1 sp, rfl⟩ ⟨c.1 sp, rfl⟩ : K)) = 0 := by
  by_cases h0 : ((∑ i ∈ c.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) +
      (∑ i ∈ b.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) +
      (∑ i ∈ a.1 ⟨2 * r.1, by omega⟩, (2 * i + 1))) % 2 = 1
  · refine Finset.prod_eq_zero (Finset.mem_univ (⟨2 * r.1, by omega⟩ : Fin (2 * R))) ?_
    rw [local_conc_step3.2.1 _ _ _ _ _ _ h0]; simp
  · have h1 : ((∑ i ∈ c.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) +
        (∑ i ∈ b.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) +
        (∑ i ∈ a.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1))) % 2 = 1 := by omega
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * R))) ?_
    rw [local_conc_step3.2.1 _ _ _ _ _ _ h1]; simp

private lemma part5b_seam_crossing :
    let twoPt := Classical.choose cauchy_cluster_fusion
    let seamShiftZ := Classical.choose local_conc_step1.1
    ∀ (K : Type) [Field K] (S : ℕ) (t : Fin S → K) (_ht : Function.Injective t)
      (active : Finset (Fin S)) (e_arr o_c : Fin S)
      (_he : e_arr ∈ active) (_ho : o_c ∈ active) (_hne : o_c ≠ e_arr)
      (seams : Finset (Fin S)) (_hseams_sub : seams ⊆ active)
      (_he_s : e_arr ∈ seams) (_ho_s : o_c ∉ seams)
      (L_A : ℕ) (_hL : 1 ≤ L_A) (M_w E_old E_new : ℕ) (_hle : E_new + M_w ≤ E_old),
      let J_max_arr : Fin S → ℤ := fun u =>
        if u = o_c then (seams.card * (L_A - 1) : ℤ)
        else if u ∈ seams then -(L_A : ℤ) else -1
      ∃ w_arr : Fin (M_w + 1) → Fin S → ℤ → K,
        ∀ (R : ℕ) (E_A : Fin S → ℕ)
          (I_A : ∀ u : Fin S, StrictPartPow (2 * R) (E_A u))
          (w_A : StrictPartPow (2 * R) M_w),
          E_A e_arr = E_new →
          (∀ u : Fin S, u ∉ active → E_A u = 0) →
          (∀ (u : Fin S) (r : Fin R),
            (∑ i ∈ (I_A u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ (I_A u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          (∀ r : Fin R,
            (∑ i ∈ w_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ w_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          (∑ a : StrictPartPow (2 * R) E_old,
            if ∀ r : Fin R,
                (∑ i ∈ a.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                (∑ i ∈ a.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
              (∏ sp : Fin (2 * R),
                (twoPt (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
                  (∑ i ∈ w_A.1 sp, (2 * i + 1))
                  (∑ i ∈ a.1 sp, (2 * i + 1))
                  ⟨a.1 sp, rfl⟩ ⟨w_A.1 sp, rfl⟩ ⟨(I_A e_arr).1 sp, rfl⟩ : K)) *
              (∏ sp : Fin (2 * R),
                pfaffianList (cauchyPairEntry t)
                  (cauchyVerts
                    (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1)
                      else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                    (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩
                      else ⟨(I_A w).1 sp, by simp [hw]⟩)))
            else 0) =
          (∏ sp : Fin (2 * R),
            (((-1 : ℤ) ^ ((w_A.1 sp).card * ((w_A.1 sp).card + 1) / 2)) : K)) *
          ∑ j : Fin (M_w + 1),
            if (E_old + E_new + j.1) % 2 = 0 then
              ∑ u ∈ active,
                let B_cap : ℕ := Int.toNat ((E_A u + j.1 : ℤ) + 2 * J_max_arr u)
                ∑ E'_A : Fin (B_cap + 1),
                  if (E'_A.1 : ℤ) ≤ (E_A u + j.1 : ℤ) + 2 * J_max_arr u ∧
                     E'_A.1 % 2 = (E_A u + j.1) % 2 then
                    w_arr j u (((E'_A.1 : ℤ) - (E_A u + j.1 : ℤ)) / 2) *
                    (∑ y : StrictPartPow (2 * R) j.1,
                      if ∀ r : Fin R,
                          (∑ i ∈ y.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                          (∑ i ∈ y.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                        (∏ sp : Fin (2 * R),
                          (seamShiftZ (∑ i ∈ w_A.1 sp, (2 * i + 1))
                            (∑ i ∈ y.1 sp, (2 * i + 1))
                            ⟨w_A.1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ : K)) *
                        (∑ F_A : StrictPartPow (2 * R) E'_A.1,
                          if ∀ r : Fin R,
                              (∑ i ∈ F_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                              (∑ i ∈ F_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                            (∏ sp : Fin (2 * R),
                              (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1))
                                (∑ i ∈ y.1 sp, (2 * i + 1))
                                (∑ i ∈ (I_A u).1 sp, (2 * i + 1))
                                ⟨(I_A u).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                            (∏ sp : Fin (2 * R),
                              pfaffianList (cauchyPairEntry t)
                                (cauchyVerts
                                  (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                                    else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                                  (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩
                                    else ⟨(I_A w).1 sp, by simp [hw]⟩)))
                          else 0)
                      else 0)
                  else 0
            else 0 := by
  intro twoPt seamShiftZ K _ S t ht active e_arr o_c he ho hne seams hseams_sub he_s ho_s L_A hL M_w E_old E_new hle J_max_arr
  let m := active.card
  let eAct : Fin m ≃o active := active.orderIsoOfFin rfl
  let φ : Fin m ↪ Fin S := ⟨fun i => (eAct i).1, fun _ _ h => eAct.injective (Subtype.ext h)⟩
  let t_m : Fin m → K := fun i => t (φ i)
  have ht_m : Function.Injective t_m := fun _ _ h => φ.injective (ht h)
  let e_m : Fin m := eAct.symm ⟨e_arr, he⟩
  let o_m : Fin m := eAct.symm ⟨o_c, ho⟩
  have hne_m : o_m ≠ e_m := fun h => hne (congrArg Subtype.val (eAct.symm.injective h))
  let seams_m : Finset (Fin m) := Finset.univ.filter fun i => φ i ∈ seams
  have hseams_card : seams_m.card = seams.card := by
    refine Finset.card_bij (fun i _ => φ i) (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h => φ.injective h) (fun s hs => ?_)
    refine ⟨eAct.symm ⟨s, hseams_sub hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · show (eAct (eAct.symm ⟨s, hseams_sub hs⟩)).1 ∈ seams; simpa using hs
    · show (eAct (eAct.symm ⟨s, hseams_sub hs⟩)).1 = s; simp
  have he_sm : e_m ∈ seams_m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    show (eAct (eAct.symm ⟨e_arr, he⟩)).1 ∈ seams; simpa using he_s⟩
  have ho_sm : o_m ∉ seams_m := fun h => by
    have h1 := (Finset.mem_filter.mp h).2
    have h2 : φ o_m = o_c := congrArg Subtype.val (eAct.apply_symm_apply ⟨o_c, ho⟩)
    rw [h2] at h1; exact ho_s h1
  let w_arr_m : Fin (M_w + 1) → Fin m → ℤ → K := fun j =>
    (local_conc_step3.2.2.2 K m t_m ht_m e_m o_m hne_m seams_m he_sm ho_sm L_A hL
      ((E_old - (E_new + j.1)) / 2)).choose
  have hw_arr_m : ∀ j : Fin (M_w + 1),
      ∀ (R : ℕ) (E_m : Fin m → ℕ) (M_y : ℕ)
        (I_m : ∀ u : Fin m, StrictPartPow (2 * R) (E_m u))
        (y : StrictPartPow (2 * R) M_y),
        (∀ (u : Fin m) (r : Fin R),
          (∑ i ∈ (I_m u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ (I_m u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
        (∀ r : Fin R,
          (∑ i ∈ y.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ y.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
        let J_0 := (E_old - (E_new + j.1)) / 2
        let E_old_m := E_m e_m + M_y + 2 * J_0
        (∑ a : StrictPartPow (2 * R) E_old_m,
          (∏ sp : Fin (2 * R),
            (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
              (∑ i ∈ (I_m e_m).1 sp, (2 * i + 1))
              ⟨(I_m e_m).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) *
          (∏ sp : Fin (2 * R),
            pfaffianList (cauchyPairEntry t_m)
              (cauchyVerts
                (m := fun w => if w = e_m then ∑ i ∈ a.1 sp, (2 * i + 1)
                  else ∑ i ∈ (I_m w).1 sp, (2 * i + 1))
                (fun w => if hw : w = e_m then ⟨a.1 sp, by simp [hw]⟩
                  else ⟨(I_m w).1 sp, by simp [hw]⟩)))) =
        ∑ u : Fin m,
          let J_max_m : Fin m → ℤ := fun u =>
            if u = o_m then (seams_m.card * (L_A - 1) : ℤ)
            else if u ∈ seams_m then -(L_A : ℤ) else -1
          let B_cap : ℕ := Int.toNat ((E_m u + M_y : ℤ) + 2 * J_max_m u)
          ∑ E'_A : Fin (B_cap + 1),
            if (E'_A.1 : ℤ) ≤ (E_m u + M_y : ℤ) + 2 * J_max_m u ∧
               E'_A.1 % 2 = (E_m u + M_y) % 2 then
              w_arr_m j u (((E'_A.1 : ℤ) - (E_m u + M_y : ℤ)) / 2) *
              (∑ F_A : StrictPartPow (2 * R) E'_A.1,
                if ∀ r : Fin R,
                    (∑ i ∈ F_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                    (∑ i ∈ F_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                  (∏ sp : Fin (2 * R),
                    (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
                      (∑ i ∈ (I_m u).1 sp, (2 * i + 1))
                      ⟨(I_m u).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                  (∏ sp : Fin (2 * R),
                    pfaffianList (cauchyPairEntry t_m)
                      (cauchyVerts
                        (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                          else ∑ i ∈ (I_m w).1 sp, (2 * i + 1))
                        (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩
                          else ⟨(I_m w).1 sp, by simp [hw]⟩)))
                else 0)
            else 0 :=
    fun j => (local_conc_step3.2.2.2 K m t_m ht_m e_m o_m hne_m seams_m he_sm ho_sm L_A hL
      ((E_old - (E_new + j.1)) / 2)).choose_spec
  refine ⟨fun j u δ => if hu : u ∈ active then w_arr_m j (eAct.symm ⟨u, hu⟩) δ else 0, ?_⟩
  intro R E_A I_A w_A hEarr hzero htwinI htwinW
  have hstep1 := (Classical.choose_spec local_conc_step1.1).2
  -- Expand `∏ sp, twoPt` on LHS via `local_conc_step1.1.2` cast to `K`!
  have htrans_a : ∀ a : StrictPartPow (2 * R) E_old,
      (∏ sp : Fin (2 * R),
        (twoPt (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
          (∑ i ∈ w_A.1 sp, (2 * i + 1))
          (∑ i ∈ a.1 sp, (2 * i + 1))
          ⟨a.1 sp, rfl⟩ ⟨w_A.1 sp, rfl⟩ ⟨(I_A e_arr).1 sp, rfl⟩ : K)) =
      (∏ sp : Fin (2 * R), (((-1 : ℤ) ^ ((w_A.1 sp).card * ((w_A.1 sp).card + 1) / 2)) : K)) *
      ∑ j : Fin (M_w + 1), ∑ y : StrictPartPow (2 * R) j.1,
        (∏ sp : Fin (2 * R),
          (seamShiftZ (∑ i ∈ w_A.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
            ⟨w_A.1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ : K)) *
        (∏ sp : Fin (2 * R),
          (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
            (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
            ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) := fun a => by
    have hZ := hstep1 (2 * R) E_old (E_A e_arr) M_w a w_A (I_A e_arr)
    have hK := congrArg (Int.castRingHom K) hZ
    simpa only [map_prod, map_mul, map_sum, map_pow, Int.coe_castRingHom] using hK
  -- Pull sign outside and swap `∑ a` inside `∑ j, ∑ y`!
  have hLHS_1 :
      (∑ a : StrictPartPow (2 * R) E_old,
        if ∀ r : Fin R,
            (∑ i ∈ a.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ a.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
          (∏ sp : Fin (2 * R),
            (twoPt (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
              (∑ i ∈ w_A.1 sp, (2 * i + 1))
              (∑ i ∈ a.1 sp, (2 * i + 1))
              ⟨a.1 sp, rfl⟩ ⟨w_A.1 sp, rfl⟩ ⟨(I_A e_arr).1 sp, rfl⟩ : K)) *
          (∏ sp : Fin (2 * R),
            pfaffianList (cauchyPairEntry t)
              (cauchyVerts
                (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1)
                  else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩
                  else ⟨(I_A w).1 sp, by simp [hw]⟩)))
        else 0) =
      (∏ sp : Fin (2 * R), (((-1 : ℤ) ^ ((w_A.1 sp).card * ((w_A.1 sp).card + 1) / 2)) : K)) *
      ∑ j : Fin (M_w + 1),
        ∑ y : StrictPartPow (2 * R) j.1,
          (∏ sp : Fin (2 * R),
            (seamShiftZ (∑ i ∈ w_A.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
              ⟨w_A.1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ : K)) *
          (∑ a : StrictPartPow (2 * R) E_old,
            if ∀ r : Fin R,
                (∑ i ∈ a.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                (∑ i ∈ a.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
              (∏ sp : Fin (2 * R),
                (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
                  (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
                  ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) *
              (∏ sp : Fin (2 * R),
                pfaffianList (cauchyPairEntry t)
                  (cauchyVerts
                    (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1)
                      else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                    (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩
                      else ⟨(I_A w).1 sp, by simp [hw]⟩)))
            else 0) := by
    rw [Finset.mul_sum]
    conv_rhs => arg 2; ext j; rw [Finset.mul_sum]
    conv_rhs => arg 2; ext j; arg 2; ext y; rw [Finset.mul_sum, Finset.mul_sum]
    conv_rhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with hta
    · rw [htrans_a a, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    · simp
  rw [hLHS_1]; congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hpar_j : (E_old + E_new + j.1) % 2 = 0
  · rw [if_pos hpar_j]
    have hE_eq : E_A (φ e_m) + j.1 + 2 * ((E_old - (E_new + j.1)) / 2) = E_old := by
      have hφe : φ e_m = e_arr := congrArg Subtype.val (eAct.apply_symm_apply ⟨e_arr, he⟩)
      rw [hφe, hEarr]; omega
    -- Restrict `y` to twin-parity and evaluate inner `∑ a` via `hw_arr_m`!
    have hy_step : ∀ y : StrictPartPow (2 * R) j.1,
        (∏ sp : Fin (2 * R),
          (seamShiftZ (∑ i ∈ w_A.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
            ⟨w_A.1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ : K)) *
        (∑ a : StrictPartPow (2 * R) E_old,
          if ∀ r : Fin R,
              (∑ i ∈ a.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
              (∑ i ∈ a.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
            (∏ sp : Fin (2 * R),
              (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
                (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
                ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) *
            (∏ sp : Fin (2 * R),
              pfaffianList (cauchyPairEntry t)
                (cauchyVerts
                  (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1)
                    else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                  (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩
                    else ⟨(I_A w).1 sp, by simp [hw]⟩)))
          else 0) =
        ∑ u ∈ active,
          let B_cap : ℕ := Int.toNat ((E_A u + j.1 : ℤ) + 2 * J_max_arr u)
          ∑ E'_A : Fin (B_cap + 1),
            if (E'_A.1 : ℤ) ≤ (E_A u + j.1 : ℤ) + 2 * J_max_arr u ∧
               E'_A.1 % 2 = (E_A u + j.1) % 2 then
              (if hu : u ∈ active then w_arr_m j (eAct.symm ⟨u, hu⟩) (((E'_A.1 : ℤ) - (E_A u + j.1 : ℤ)) / 2) else 0) *
              (if ∀ r : Fin R,
                  (∑ i ∈ y.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                  (∑ i ∈ y.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                (∏ sp : Fin (2 * R),
                  (seamShiftZ (∑ i ∈ w_A.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
                    ⟨w_A.1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ : K)) *
                (∑ F_A : StrictPartPow (2 * R) E'_A.1,
                  if ∀ r : Fin R,
                      (∑ i ∈ F_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                      (∑ i ∈ F_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                    (∏ sp : Fin (2 * R),
                      (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
                        (∑ i ∈ (I_A u).1 sp, (2 * i + 1))
                        ⟨(I_A u).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                    (∏ sp : Fin (2 * R),
                      pfaffianList (cauchyPairEntry t)
                        (cauchyVerts
                          (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                            else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                          (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩
                            else ⟨(I_A w).1 sp, by simp [hw]⟩)))
                  else 0)
              else 0)
            else 0 := fun y => by
      by_cases htwY : ∀ r : Fin R,
          (∑ i ∈ y.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ y.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2
      · -- Drop `if twinParity a` and reindex `a`-sum to `Fin m`, then apply `hw_arr_m`!
        have ha_eq :
            (∑ a : StrictPartPow (2 * R) E_old,
              if ∀ r : Fin R,
                  (∑ i ∈ a.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                  (∑ i ∈ a.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                (∏ sp : Fin (2 * R),
                  (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
                    (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
                    ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) *
                (∏ sp : Fin (2 * R),
                  pfaffianList (cauchyPairEntry t)
                    (cauchyVerts
                      (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1)
                        else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                      (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩
                        else ⟨(I_A w).1 sp, by simp [hw]⟩)))
              else 0) =
            ∑ a : StrictPartPow (2 * R) (E_A (φ e_m) + j.1 + 2 * ((E_old - (E_new + j.1)) / 2)),
              (∏ sp : Fin (2 * R),
                (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
                  (∑ i ∈ (I_A (φ e_m)).1 sp, (2 * i + 1))
                  ⟨(I_A (φ e_m)).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) *
              (∏ sp : Fin (2 * R),
                pfaffianList (cauchyPairEntry t_m)
                  (cauchyVerts
                    (m := fun w => if w = e_m then ∑ i ∈ a.1 sp, (2 * i + 1)
                      else ∑ i ∈ (I_A (φ w)).1 sp, (2 * i + 1))
                    (fun w => if hw : w = e_m then ⟨a.1 sp, by simp [hw]⟩
                      else ⟨(I_A (φ w)).1 sp, by simp [hw]⟩))) := by
          let eA_cast : StrictPartPow (2 * R) E_old ≃
              StrictPartPow (2 * R) (E_A (φ e_m) + j.1 + 2 * ((E_old - (E_new + j.1)) / 2)) :=
            { toFun := fun a => ⟨a.1, a.2.trans hE_eq.symm⟩
              invFun := fun a => ⟨a.1, a.2.trans hE_eq⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          refine Finset.sum_equiv eA_cast (by simp) fun a _ => ?_
          have hφe : φ e_m = e_arr := congrArg Subtype.val (eAct.apply_symm_apply ⟨e_arr, he⟩)
          by_cases hta : ∀ r : Fin R,
              (∑ i ∈ a.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
              (∑ i ∈ a.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2
          · rw [if_pos hta]
            congr 1
            · refine Finset.prod_congr rfl fun sp _ => ?_
              have htwo_eq : ∀ (u₁ u₂ : Fin S), u₁ = u₂ →
                  twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
                    (∑ i ∈ (I_A u₁).1 sp, (2 * i + 1)) ⟨(I_A u₁).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ =
                  twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
                    (∑ i ∈ (I_A u₂).1 sp, (2 * i + 1)) ⟨(I_A u₂).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ := by
                rintro u₁ _ rfl; rfl
              exact congrArg Int.cast (htwo_eq e_arr (φ e_m) hφe.symm)
            · let E_a : Fin S → ℕ := fun w => if w = e_arr then E_old else E_A w
              let I_a : ∀ w : Fin S, StrictPartPow (2 * R) (E_a w) := fun w =>
                if hw : w = e_arr then ⟨a.1, by simp [E_a, hw, a.2]⟩
                else ⟨(I_A w).1, by simp [E_a, hw, (I_A w).2]⟩
              have hzero_a : ∀ w : Fin S, (∀ i : Fin m, φ i ≠ w) → E_a w = 0 := by
                intro w hnot
                have hne_e : w ≠ e_arr := fun h => hnot e_m (hφe.trans h.symm)
                simp only [E_a, if_neg hne_e]
                exact hzero w fun hw => hnot (eAct.symm ⟨w, hw⟩) (congrArg Subtype.val (eAct.apply_symm_apply ⟨w, hw⟩))
              have htwin_a : ∀ (w : Fin S) (r : Fin R),
                  (∑ x ∈ (I_a w).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                  (∑ x ∈ (I_a w).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2 := fun w r => by
                dsimp only [I_a]; split_ifs
                · exact hta r
                · exact htwinI w r
              have hre := prod_pfaffianList_reindex_twin t φ E_a I_a hzero_a htwin_a
              refine (Finset.prod_congr rfl fun sp _ => ?_).trans (hre.trans (Finset.prod_congr rfl fun sp _ => ?_))
              · congr 1; unfold cauchyVerts; refine List.flatMap_congr fun w _ => ?_
                dsimp only [I_a]; split_ifs <;> rfl
              · congr 1; unfold cauchyVerts; refine List.flatMap_congr fun i _ => ?_
                dsimp only [I_a, eA_cast, Equiv.coe_fn_mk]
                by_cases hie : i = e_m
                · subst hie; simp [hφe]
                · have hne_e : φ i ≠ e_arr := fun h => hie (φ.injective (h.trans hφe.symm))
                  simp [hie, hne_e]
          · rw [if_neg hta]
            push Not at hta; obtain ⟨r0, hr0⟩ := hta
            have hmis : ((∑ i ∈ a.1 ⟨2 * r0.1, by omega⟩, (2 * i + 1)) +
                (∑ i ∈ y.1 ⟨2 * r0.1, by omega⟩, (2 * i + 1)) +
                (∑ i ∈ (I_A (φ e_m)).1 ⟨2 * r0.1, by omega⟩, (2 * i + 1))) % 2 ≠
                ((∑ i ∈ a.1 ⟨2 * r0.1 + 1, by omega⟩, (2 * i + 1)) +
                (∑ i ∈ y.1 ⟨2 * r0.1 + 1, by omega⟩, (2 * i + 1)) +
                (∑ i ∈ (I_A (φ e_m)).1 ⟨2 * r0.1 + 1, by omega⟩, (2 * i + 1))) % 2 := by
              have h1 := htwY r0; have h2 := htwinI (φ e_m) r0; omega
            have h0 := prod_twoPt_eq_zero_of_twin_mismatch (K := K) (I_A (φ e_m)) y (eA_cast a) r0 hmis
            symm; rw [h0, zero_mul]
        rw [ha_eq, hw_arr_m j R (fun i => E_A (φ i)) j.1 (fun i => I_A (φ i)) y (fun i r => htwinI (φ i) r) htwY]
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun (i : Fin m) _ => φ i) (fun i _ => (eAct i).2)
          (fun _ _ _ _ h => φ.injective h)
          (fun u hu => ⟨eAct.symm ⟨u, hu⟩, Finset.mem_univ _, congrArg Subtype.val (eAct.apply_symm_apply ⟨u, hu⟩)⟩)
          (fun i _ => ?_)
        have hJ_eq : (if i = o_m then (seams_m.card * (L_A - 1) : ℤ)
            else if i ∈ seams_m then -(L_A : ℤ) else -1) = J_max_arr (φ i) := by
          dsimp only [J_max_arr]
          have ho_iff : i = o_m ↔ φ i = o_c := by
            constructor
            · rintro rfl; exact congrArg Subtype.val (eAct.apply_symm_apply ⟨o_c, ho⟩)
            · intro h; apply eAct.injective; apply Subtype.ext
              have h' : (eAct i).1 = o_c := h
              simpa [o_m] using h'
          have hs_iff : i ∈ seams_m ↔ φ i ∈ seams := by simp [seams_m]
          rw [hseams_card]; by_cases h1 : i = o_m
          · rw [if_pos h1, if_pos (ho_iff.mp h1)]
          · rw [if_neg h1, if_neg (mt ho_iff.mpr h1)]
            by_cases h2 : i ∈ seams_m
            · rw [if_pos h2, if_pos (hs_iff.mp h2)]
            · rw [if_neg h2, if_neg (mt hs_iff.mpr h2)]
        dsimp only
        rw [Finset.mul_sum]
        have hB_eq : Int.toNat ((E_A (φ i) + j.1 : ℤ) + 2 * (if i = o_m then (seams_m.card * (L_A - 1) : ℤ)
            else if i ∈ seams_m then -(L_A : ℤ) else -1)) + 1 =
            Int.toNat ((E_A (φ i) + j.1 : ℤ) + 2 * J_max_arr (φ i)) + 1 := by rw [hJ_eq]
        refine Finset.sum_equiv (Fin.castOrderIso hB_eq).toEquiv (by simp) fun E'_A _ => ?_
        have hcast_val : ((Fin.castOrderIso hB_eq).toEquiv E'_A).1 = E'_A.1 := rfl
        simp only [hJ_eq, hcast_val]
        by_cases hcond : (E'_A.1 : ℤ) ≤ (E_A (φ i) + j.1 : ℤ) + 2 * J_max_arr (φ i) ∧
            E'_A.1 % 2 = (E_A (φ i) + j.1) % 2
        · rw [if_pos hcond, if_pos hcond, dif_pos (show φ i ∈ active from (eAct i).2), if_pos htwY,
              show eAct.symm ⟨φ i, (eAct i).2⟩ = i from eAct.symm_apply_apply i]
          rw [mul_left_comm]; congr 1; congr 1
          refine Finset.sum_congr rfl fun F_A _ => ?_
          by_cases htf : ∀ r : Fin R,
              (∑ x ∈ F_A.1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
              (∑ x ∈ F_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2
          · rw [if_pos htf, if_pos htf]
            congr 1
            let E_f : Fin S → ℕ := fun w => if w = φ i then E'_A.1 else E_A w
            let I_f : ∀ w : Fin S, StrictPartPow (2 * R) (E_f w) := fun w =>
              if hw : w = φ i then ⟨F_A.1, by simp [E_f, hw, F_A.2]⟩
              else ⟨(I_A w).1, by simp [E_f, hw, (I_A w).2]⟩
            have hzero_f : ∀ w : Fin S, (∀ k : Fin m, φ k ≠ w) → E_f w = 0 := by
              intro w hnot
              have hne_i : w ≠ φ i := Ne.symm (hnot i)
              simp only [E_f, if_neg hne_i]
              exact hzero w fun hw => hnot (eAct.symm ⟨w, hw⟩) (congrArg Subtype.val (eAct.apply_symm_apply ⟨w, hw⟩))
            have htwin_f : ∀ (w : Fin S) (r : Fin R),
                (∑ x ∈ (I_f w).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                (∑ x ∈ (I_f w).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2 := fun w r => by
              dsimp only [I_f]
              by_cases hw : w = φ i
              · rw [dif_pos hw]; exact htf r
              · rw [dif_neg hw]; exact htwinI w r
            have hre := prod_pfaffianList_reindex_twin t φ E_f I_f hzero_f htwin_f
            symm
            refine (Finset.prod_congr rfl fun sp _ => ?_).trans (hre.trans (Finset.prod_congr rfl fun sp _ => ?_))
            · congr 1; unfold cauchyVerts; refine List.flatMap_congr fun w _ => ?_
              dsimp only [I_f]
              by_cases hw : w = φ i
              · rw [dif_pos hw, dif_pos hw]
              · rw [dif_neg hw, dif_neg hw]
            · congr 1; unfold cauchyVerts; refine List.flatMap_congr fun k _ => ?_
              dsimp only [I_f]
              by_cases hki : k = i
              · subst hki; simp
              · have hne_i : φ k ≠ φ i := fun h => hki (φ.injective h)
                simp [hki, hne_i]
          · rw [if_neg htf, if_neg htf]
        · rw [if_neg hcond, if_neg hcond, mul_zero]
      · -- `¬ htwY`: both sides are 0!
        push Not at htwY; obtain ⟨r0, hr0⟩ := htwY
        have hL0 : (∑ a : StrictPartPow (2 * R) E_old,
            if ∀ r : Fin R,
                (∑ i ∈ a.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                (∑ i ∈ a.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
              (∏ sp : Fin (2 * R),
                (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
                  (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
                  ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) *
              (∏ sp : Fin (2 * R),
                pfaffianList (cauchyPairEntry t)
                  (cauchyVerts
                    (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1)
                      else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                    (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩
                      else ⟨(I_A w).1 sp, by simp [hw]⟩)))
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          split_ifs with hta
          · have hmis : ((∑ i ∈ a.1 ⟨2 * r0.1, by omega⟩, (2 * i + 1)) +
                (∑ i ∈ y.1 ⟨2 * r0.1, by omega⟩, (2 * i + 1)) +
                (∑ i ∈ (I_A e_arr).1 ⟨2 * r0.1, by omega⟩, (2 * i + 1))) % 2 ≠
                ((∑ i ∈ a.1 ⟨2 * r0.1 + 1, by omega⟩, (2 * i + 1)) +
                (∑ i ∈ y.1 ⟨2 * r0.1 + 1, by omega⟩, (2 * i + 1)) +
                (∑ i ∈ (I_A e_arr).1 ⟨2 * r0.1 + 1, by omega⟩, (2 * i + 1))) % 2 := by
              have h1 := hta r0; have h2 := htwinI e_arr r0; omega
            rw [prod_twoPt_eq_zero_of_twin_mismatch (K := K) (I_A e_arr) y a r0 hmis, zero_mul]
          · rfl
        rw [hL0, mul_zero]; symm
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun E'_A _ => ?_
        split_ifs with hcond htw
        · exact (hr0 (htw r0)).elim
        · rw [mul_zero]
        · rfl
    rw [Finset.sum_congr rfl fun y _ => hy_step y, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E'_A _ => ?_
    split_ifs with hcond
    · rw [← Finset.mul_sum]; simp only [dif_pos hu]
    · simp
  · rw [if_neg hpar_j]
    refine Finset.sum_eq_zero fun y _ => ?_
    have hL0 : (∑ a : StrictPartPow (2 * R) E_old,
        if ∀ r : Fin R,
            (∑ i ∈ a.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ a.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
          (∏ sp : Fin (2 * R),
            (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
              (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
              ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) *
          (∏ sp : Fin (2 * R),
            pfaffianList (cauchyPairEntry t)
              (cauchyVerts
                (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1)
                  else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩
                  else ⟨(I_A w).1 sp, by simp [hw]⟩)))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs
      · have hodd : (E_A e_arr + j.1 + E_old) % 2 = 1 := by rw [hEarr]; omega
        rw [prod_twoPt_eq_zero_of_odd_sum (K := K) (I_A e_arr) y a hodd, zero_mul]
      · rfl
    rw [hL0, mul_zero]

/-! ## Section 4: Part (5c) — Chunk-splitting equivalence and Cauchy–Schwarz bounds -/

private def part5c_idx (M_ch r₀ : ℕ) (j : Fin M_ch) (sp : Fin (2 * r₀)) :
    Fin (2 * (M_ch * r₀)) :=
  ⟨j.1 * (2 * r₀) + sp.1, by
    have hj := j.2; have hsp := sp.2
    have h2 : 2 * (M_ch * r₀) = M_ch * (2 * r₀) := by ring
    rw [h2]
    calc j.1 * (2 * r₀) + sp.1 < j.1 * (2 * r₀) + (2 * r₀) := Nat.add_lt_add_left hsp _
      _ = (j.1 + 1) * (2 * r₀) := by ring
      _ ≤ M_ch * (2 * r₀) := Nat.mul_le_mul_right _ hj⟩

private def part5c_eProd (M_ch r₀ : ℕ) (hr₀ : 1 ≤ r₀) :
    Fin M_ch × Fin (2 * r₀) ≃ Fin (2 * (M_ch * r₀)) where
  toFun p := part5c_idx M_ch r₀ p.1 p.2
  invFun sp :=
    (⟨sp.1 / (2 * r₀), by
        have hpos : 0 < 2 * r₀ := by omega
        have h2 : 2 * (M_ch * r₀) = M_ch * (2 * r₀) := by ring
        exact (Nat.div_lt_iff_lt_mul hpos).mpr (h2 ▸ sp.2)⟩,
     ⟨sp.1 % (2 * r₀), Nat.mod_lt _ (by omega)⟩)
  left_inv p := by
    have hpos : 0 < 2 * r₀ := by omega
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · dsimp [part5c_idx]
      rw [Nat.mul_comm p.1.1 (2 * r₀), Nat.mul_add_div hpos, Nat.div_eq_of_lt p.2.2, add_zero]
    · dsimp [part5c_idx]
      rw [Nat.mul_comm p.1.1 (2 * r₀), Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv sp := Fin.ext (by
    dsimp [part5c_idx]
    rw [Nat.mul_comm (sp.1 / (2 * r₀)) (2 * r₀), Nat.div_add_mod])

private lemma part5c_chunk_equiv (M_ch r₀ E : ℕ) (_hM : 1 ≤ M_ch) (hr₀ : 1 ≤ r₀) :
    ∃ eChunk :
      { F : StrictPartPow (2 * (M_ch * r₀)) E //
          ∀ r : Fin (M_ch * r₀),
            (∑ i ∈ F.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ F.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 } ≃
      Σ e : { e : Fin M_ch → Fin (E + 1) // (∑ j : Fin M_ch, (e j).1) = E },
        ∀ j : Fin M_ch,
          { F_j : StrictPartPow (2 * r₀) (e.1 j).1 //
              ∀ r : Fin r₀,
                (∑ i ∈ F_j.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                (∑ i ∈ F_j.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 },
      ∀ (F : { F : StrictPartPow (2 * (M_ch * r₀)) E //
          ∀ r : Fin (M_ch * r₀),
            (∑ i ∈ F.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ F.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 })
        (j : Fin M_ch) (sp : Fin (2 * r₀)),
        ((eChunk F).2 j).1.1 sp = F.1.1 (part5c_idx M_ch r₀ j sp) := by
  let eP := part5c_eProd M_ch r₀ hr₀
  have hsum_split : ∀ (f : Fin (2 * (M_ch * r₀)) → ℕ),
      (∑ sp : Fin (2 * (M_ch * r₀)), f sp) =
      ∑ j : Fin M_ch, ∑ sp : Fin (2 * r₀), f (part5c_idx M_ch r₀ j sp) := fun f => by
    rw [← Equiv.sum_comp eP, Fintype.sum_prod_type]; rfl
  let toF :
      { F : StrictPartPow (2 * (M_ch * r₀)) E //
          ∀ r : Fin (M_ch * r₀),
            (∑ i ∈ F.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ F.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 } →
      Σ e : { e : Fin M_ch → Fin (E + 1) // (∑ j : Fin M_ch, (e j).1) = E },
        ∀ j : Fin M_ch,
          { F_j : StrictPartPow (2 * r₀) (e.1 j).1 //
              ∀ r : Fin r₀,
                (∑ i ∈ F_j.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                (∑ i ∈ F_j.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 } := fun F =>
    let e_val : Fin M_ch → ℕ := fun j =>
      ∑ sp : Fin (2 * r₀), ∑ i ∈ F.1.1 (part5c_idx M_ch r₀ j sp), (2 * i + 1)
    have he_sum : (∑ j : Fin M_ch, e_val j) = E := by
      rw [← hsum_split (fun sp => ∑ i ∈ F.1.1 sp, (2 * i + 1))]; exact F.1.2
    have he_le : ∀ j : Fin M_ch, e_val j ≤ E := fun j => by
      rw [← he_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    ⟨⟨fun j => ⟨e_val j, Nat.lt_succ_of_le (he_le j)⟩, he_sum⟩,
     fun j => ⟨⟨fun sp => F.1.1 (part5c_idx M_ch r₀ j sp), rfl⟩, fun r => by
       have hr_lt : j.1 * r₀ + r.1 < M_ch * r₀ := by
         calc j.1 * r₀ + r.1 < j.1 * r₀ + r₀ := Nat.add_lt_add_left r.2 _
           _ = (j.1 + 1) * r₀ := by ring
           _ ≤ M_ch * r₀ := Nat.mul_le_mul_right _ j.2
       have h1 : part5c_idx M_ch r₀ j ⟨2 * r.1, by omega⟩ =
           ⟨2 * (j.1 * r₀ + r.1), by omega⟩ := Fin.ext (by dsimp [part5c_idx]; ring)
       have h2 : part5c_idx M_ch r₀ j ⟨2 * r.1 + 1, by omega⟩ =
           ⟨2 * (j.1 * r₀ + r.1) + 1, by omega⟩ := Fin.ext (by dsimp [part5c_idx]; ring)
       dsimp only; rw [h1, h2]
       exact F.2 ⟨j.1 * r₀ + r.1, hr_lt⟩⟩⟩
  let invF :
      (Σ e : { e : Fin M_ch → Fin (E + 1) // (∑ j : Fin M_ch, (e j).1) = E },
        ∀ j : Fin M_ch,
          { F_j : StrictPartPow (2 * r₀) (e.1 j).1 //
              ∀ r : Fin r₀,
                (∑ i ∈ F_j.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                (∑ i ∈ F_j.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 }) →
      { F : StrictPartPow (2 * (M_ch * r₀)) E //
          ∀ r : Fin (M_ch * r₀),
            (∑ i ∈ F.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ F.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 } := fun ⟨e, F_ch⟩ =>
    ⟨⟨fun sp => let p := eP.symm sp; (F_ch p.1).1.1 p.2, by
      rw [hsum_split]
      have h1 : ∀ j : Fin M_ch,
          (∑ sp : Fin (2 * r₀), ∑ i ∈ (F_ch (eP.symm (part5c_idx M_ch r₀ j sp)).1).1.1
            (eP.symm (part5c_idx M_ch r₀ j sp)).2, (2 * i + 1)) = (e.1 j).1 := fun j => by
        calc (∑ sp : Fin (2 * r₀), ∑ i ∈ (F_ch (eP.symm (eP (j, sp))).1).1.1
                (eP.symm (eP (j, sp))).2, (2 * i + 1))
            = ∑ sp : Fin (2 * r₀), ∑ i ∈ (F_ch j).1.1 sp, (2 * i + 1) := by
              refine Finset.sum_congr rfl fun sp _ => by rw [eP.symm_apply_apply]
          _ = (e.1 j).1 := (F_ch j).1.2
      rw [Finset.sum_congr rfl fun j _ => h1 j, e.2]⟩,
     fun r => by
       let j : Fin M_ch := ⟨r.1 / r₀, (Nat.div_lt_iff_lt_mul hr₀).mpr r.2⟩
       let r' : Fin r₀ := ⟨r.1 % r₀, Nat.mod_lt _ hr₀⟩
       have hr_eq : j.1 * r₀ + r'.1 = r.1 := by
         dsimp [j, r']; rw [Nat.mul_comm (r.1 / r₀) r₀, Nat.div_add_mod]
       have hp0 : eP.symm ⟨2 * r.1, by omega⟩ = (j, ⟨2 * r'.1, by omega⟩) := by
         rw [Equiv.symm_apply_eq]; apply Fin.ext
         change 2 * r.1 = j.1 * (2 * r₀) + 2 * r'.1
         rw [show j.1 * (2 * r₀) = 2 * (j.1 * r₀) by ring]; omega
       have hp1 : eP.symm ⟨2 * r.1 + 1, by omega⟩ = (j, ⟨2 * r'.1 + 1, by omega⟩) := by
         rw [Equiv.symm_apply_eq]; apply Fin.ext
         change 2 * r.1 + 1 = j.1 * (2 * r₀) + (2 * r'.1 + 1)
         rw [show j.1 * (2 * r₀) = 2 * (j.1 * r₀) by ring]; omega
       have hpair : ∀ (p₁ p₂ : Fin M_ch × Fin (2 * r₀)), p₁ = p₂ →
           (F_ch p₁.1).1.1 p₁.2 = (F_ch p₂.1).1.1 p₂.2 := by rintro p₁ _ rfl; rfl
       rw [hpair _ _ hp0, hpair _ _ hp1]
       exact (F_ch j).2 r'⟩
  refine ⟨{ toFun := toF, invFun := invF, left_inv := ?_, right_inv := ?_ }, fun _ _ _ => rfl⟩
  · intro F
    apply Subtype.ext; apply Subtype.ext; funext sp
    dsimp only [toF, invF]
    exact congrArg F.1.1 (eP.apply_symm_apply sp)
  · rintro ⟨e, F_ch⟩
    have he : (toF (invF ⟨e, F_ch⟩)).1 = e := by
      apply Subtype.ext; funext j; apply Fin.ext; dsimp only [toF, invF]
      calc (∑ sp : Fin (2 * r₀), ∑ i ∈ (F_ch (eP.symm (eP (j, sp))).1).1.1
              (eP.symm (eP (j, sp))).2, (2 * i + 1))
          = ∑ sp : Fin (2 * r₀), ∑ i ∈ (F_ch j).1.1 sp, (2 * i + 1) := by
            refine Finset.sum_congr rfl fun sp _ => by rw [eP.symm_apply_apply]
        _ = (e.1 j).1 := (F_ch j).1.2
    refine Sigma.ext he ?_
    have hheq : ∀ (e₁ e₂ : { e : Fin M_ch → Fin (E + 1) // (∑ j : Fin M_ch, (e j).1) = E })
        (_h : e₁ = e₂)
        (g₁ : ∀ j : Fin M_ch, { F_j : StrictPartPow (2 * r₀) (e₁.1 j).1 //
            ∀ r : Fin r₀, (∑ i ∈ F_j.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
              (∑ i ∈ F_j.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 })
        (g₂ : ∀ j : Fin M_ch, { F_j : StrictPartPow (2 * r₀) (e₂.1 j).1 //
            ∀ r : Fin r₀, (∑ i ∈ F_j.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
              (∑ i ∈ F_j.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 }),
        (∀ j sp, (g₁ j).1.1 sp = (g₂ j).1.1 sp) → HEq g₁ g₂ := by
      rintro e₁ _ rfl g₁ g₂ hg
      rw [heq_eq_eq]; funext j; apply Subtype.ext; apply Subtype.ext; funext sp; exact hg j sp
    refine hheq _ _ he _ _ fun j sp => ?_
    dsimp only [toF, invF]
    have hpair : ∀ (p₁ p₂ : Fin M_ch × Fin (2 * r₀)), p₁ = p₂ →
        (F_ch p₁.1).1.1 p₁.2 = (F_ch p₂.1).1.1 p₂.2 := by rintro p₁ _ rfl; rfl
    exact hpair _ _ (eP.symm_apply_apply (j, sp))

private lemma part5c_cs_real {ι : Type} (s : Finset ι) (a : ι → ℝ) (_ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 := by
  have h0 : (0 : ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : (∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2) =
      2 * ((s.card : ℝ) * (∑ i ∈ s, (a i) ^ 2) - (∑ i ∈ s, a i) ^ 2) := by
    have h1 : ∀ i ∈ s, (∑ j ∈ s, (a i - a j) ^ 2) =
        (s.card : ℝ) * (a i) ^ 2 - 2 * a i * (∑ j ∈ s, a j) + ∑ j ∈ s, (a j) ^ 2 := fun i _ => by
      have : ∀ j ∈ s, (a i - a j) ^ 2 = (a i) ^ 2 - 2 * a i * a j + (a j) ^ 2 := fun j _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ i ∈ s, 2 * a i * ∑ j ∈ s, a j) = 2 * (∑ i ∈ s, a i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [h2]; ring
  linarith

private lemma part5c_cs_nat {ι : Type} (s : Finset ι) (a : ι → ℕ) :
    (∑ i ∈ s, a i) ^ 2 ≤ s.card * ∑ i ∈ s, (a i) ^ 2 := by
  have hR := part5c_cs_real s (fun i => (a i : ℝ)) (fun _ _ => Nat.cast_nonneg _)
  exact_mod_cast hR

private lemma part5c_sqrt_sum (M r E : ℕ) (e : Fin M → ℕ) (he : (∑ j : Fin M, e j) = E) :
    (∑ j : Fin M, Nat.sqrt (r * e j)) ≤ Nat.sqrt (M * r * E) := by
  rw [Nat.le_sqrt]
  calc (∑ j : Fin M, Nat.sqrt (r * e j)) * (∑ j : Fin M, Nat.sqrt (r * e j))
      = (∑ j : Fin M, Nat.sqrt (r * e j)) ^ 2 := by ring
    _ ≤ (Finset.univ : Finset (Fin M)).card * ∑ j : Fin M, (Nat.sqrt (r * e j)) ^ 2 :=
        part5c_cs_nat Finset.univ _
    _ ≤ M * ∑ j : Fin M, (r * e j) := by
        rw [Finset.card_univ, Fintype.card_fin]
        refine Nat.mul_le_mul_left M (Finset.sum_le_sum fun j _ => ?_)
        rw [sq]; exact Nat.sqrt_le (r * e j)
    _ = M * r * E := by rw [← Finset.mul_sum, he, mul_assoc]

end SimpleOmega94.LocalConcStep5

open SimpleOmega94 in
theorem solution :
    let twoPt := Classical.choose cauchy_cluster_fusion
    let seamShiftZ := Classical.choose local_conc_step1.1
    -- (5a) Fixed-universe `Fin S` coupled `(A, B)` Frobenius departure motion (`H(s)`)
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
        (e_P S : ℕ) (ζ : Fin S → K) (_hζ : Function.Injective ζ)
        (active : Finset (Fin S)) (v o_c : Fin S)
        (_hv : v ∈ active) (_ho : o_c ∈ active) (_hvo : v ≠ o_c)
        (seams : Finset (Fin S)) (_hseams_sub : seams ⊆ active)
        (_ho_seams : o_c ∉ seams) (_hv_seams : v ∉ seams)
        (L_cut : ℕ) (_hL : 1 ≤ L_cut),
      let P : ℕ := p ^ e_P
      let active' : Finset (Fin S) := active.erase v
      let J_max : Fin S → ℤ := fun u =>
        if u = o_c then (seams.card * (L_cut - 1) : ℤ)
        else if u ∈ seams then -(L_cut : ℤ) else -1
      ∃ w_res : Fin S → ℤ → K,
        ∀ (R R' : ℕ) (E_A E_B : Fin S → ℕ)
          (I_A : ∀ u : Fin S, StrictPartPow (2 * R) (E_A u))
          (I_B : ∀ u : Fin S, StrictPartPow (2 * R') (E_B u)),
          (∀ u : Fin S, u ∉ active → E_A u = 0 ∧ E_B u = 0) →
          (∀ (u : Fin S) (r : Fin R),
            (∑ i ∈ (I_A u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ (I_A u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          (∀ (u : Fin S) (r : Fin R'),
            (∑ i ∈ (I_B u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ (I_B u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          (∏ sp : Fin (2 * R),
            pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
              (cauchyVerts (m := fun w => ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                (fun w => ⟨(I_A w).1 sp, rfl⟩))) *
          (∏ sp' : Fin (2 * R'),
            pfaffianList (cauchyPairEntry ζ)
              (cauchyVerts (m := fun w => ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                (fun w => ⟨(I_B w).1 sp', rfl⟩))) =
          ∑ u ∈ active',
            let B_cap : ℕ := Int.toNat ((P * (E_A u + E_A v) + E_B u + E_B v : ℤ) + 2 * J_max u)
            ∑ E'_A : Fin (B_cap / P + 1),
              ∑ E'_B : Fin (B_cap + 1),
                if (P * E'_A.1 + E'_B.1 : ℤ) ≤
                      (P * (E_A u + E_A v) + E_B u + E_B v : ℤ) + 2 * J_max u ∧
                   (P * E'_A.1 + E'_B.1) % 2 = (P * (E_A u + E_A v) + E_B u + E_B v) % 2 then
                  w_res u (((P * E'_A.1 + E'_B.1 : ℤ) -
                    (P * (E_A u + E_A v) + E_B u + E_B v : ℤ)) / 2) *
                  (∑ F_A : StrictPartPow (2 * R) E'_A.1,
                    if ∀ r : Fin R,
                        (∑ i ∈ F_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                        (∑ i ∈ F_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                      (∏ sp : Fin (2 * R),
                        (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1))
                          (∑ i ∈ (I_A v).1 sp, (2 * i + 1))
                          (∑ i ∈ (I_A u).1 sp, (2 * i + 1))
                          ⟨(I_A u).1 sp, rfl⟩ ⟨(I_A v).1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                      (∏ sp : Fin (2 * R),
                        pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
                          (cauchyVerts
                            (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                              else if w = v then 0 else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                            (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩
                              else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                              else ⟨(I_A w).1 sp, by simp [hw, hv']⟩)))
                    else 0) *
                  (∑ F_B : StrictPartPow (2 * R') E'_B.1,
                    if ∀ r : Fin R',
                        (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                        (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                      (∏ sp' : Fin (2 * R'),
                        (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
                          (∑ i ∈ (I_B v).1 sp', (2 * i + 1))
                          (∑ i ∈ (I_B u).1 sp', (2 * i + 1))
                          ⟨(I_B u).1 sp', rfl⟩ ⟨(I_B v).1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
                      (∏ sp' : Fin (2 * R'),
                        pfaffianList (cauchyPairEntry ζ)
                          (cauchyVerts
                            (m := fun w => if w = u then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                              else if w = v then 0 else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                            (fun w => if hw : w = u then ⟨F_B.1 sp', by simp [hw]⟩
                              else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                              else ⟨(I_B w).1 sp', by simp [hw, hv']⟩)))
                    else 0)
                else 0) ∧
    -- (5b) Fixed-universe `Fin S` seam crossing + arrival motion (`step1` + `step3.3b` + `step3.3d`)
    (∀ (K : Type) [Field K] (S : ℕ) (t : Fin S → K) (_ht : Function.Injective t)
        (active : Finset (Fin S)) (e_arr o_c : Fin S)
        (_he : e_arr ∈ active) (_ho : o_c ∈ active) (_hne : o_c ≠ e_arr)
        (seams : Finset (Fin S)) (_hseams_sub : seams ⊆ active)
        (_he_s : e_arr ∈ seams) (_ho_s : o_c ∉ seams)
        (L_A : ℕ) (_hL : 1 ≤ L_A) (M_w E_old E_new : ℕ) (_hle : E_new + M_w ≤ E_old),
      let J_max_arr : Fin S → ℤ := fun u =>
        if u = o_c then (seams.card * (L_A - 1) : ℤ)
        else if u ∈ seams then -(L_A : ℤ) else -1
      ∃ w_arr : Fin (M_w + 1) → Fin S → ℤ → K,
        ∀ (R : ℕ) (E_A : Fin S → ℕ)
          (I_A : ∀ u : Fin S, StrictPartPow (2 * R) (E_A u))
          (w_A : StrictPartPow (2 * R) M_w),
          E_A e_arr = E_new →
          (∀ u : Fin S, u ∉ active → E_A u = 0) →
          (∀ (u : Fin S) (r : Fin R),
            (∑ i ∈ (I_A u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ (I_A u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          (∀ r : Fin R,
            (∑ i ∈ w_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ w_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          (∑ a : StrictPartPow (2 * R) E_old,
            if ∀ r : Fin R,
                (∑ i ∈ a.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                (∑ i ∈ a.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
              (∏ sp : Fin (2 * R),
                (twoPt (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
                  (∑ i ∈ w_A.1 sp, (2 * i + 1))
                  (∑ i ∈ a.1 sp, (2 * i + 1))
                  ⟨a.1 sp, rfl⟩ ⟨w_A.1 sp, rfl⟩ ⟨(I_A e_arr).1 sp, rfl⟩ : K)) *
              (∏ sp : Fin (2 * R),
                pfaffianList (cauchyPairEntry t)
                  (cauchyVerts
                    (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1)
                      else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                    (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩
                      else ⟨(I_A w).1 sp, by simp [hw]⟩)))
            else 0) =
          (∏ sp : Fin (2 * R),
            (((-1 : ℤ) ^ ((w_A.1 sp).card * ((w_A.1 sp).card + 1) / 2)) : K)) *
          ∑ j : Fin (M_w + 1),
            if (E_old + E_new + j.1) % 2 = 0 then
              ∑ u ∈ active,
                let B_cap : ℕ := Int.toNat ((E_A u + j.1 : ℤ) + 2 * J_max_arr u)
                ∑ E'_A : Fin (B_cap + 1),
                  if (E'_A.1 : ℤ) ≤ (E_A u + j.1 : ℤ) + 2 * J_max_arr u ∧
                     E'_A.1 % 2 = (E_A u + j.1) % 2 then
                    w_arr j u (((E'_A.1 : ℤ) - (E_A u + j.1 : ℤ)) / 2) *
                    (∑ y : StrictPartPow (2 * R) j.1,
                      if ∀ r : Fin R,
                          (∑ i ∈ y.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                          (∑ i ∈ y.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                        (∏ sp : Fin (2 * R),
                          (seamShiftZ (∑ i ∈ w_A.1 sp, (2 * i + 1))
                            (∑ i ∈ y.1 sp, (2 * i + 1))
                            ⟨w_A.1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ : K)) *
                        (∑ F_A : StrictPartPow (2 * R) E'_A.1,
                          if ∀ r : Fin R,
                              (∑ i ∈ F_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                              (∑ i ∈ F_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                            (∏ sp : Fin (2 * R),
                              (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1))
                                (∑ i ∈ y.1 sp, (2 * i + 1))
                                (∑ i ∈ (I_A u).1 sp, (2 * i + 1))
                                ⟨(I_A u).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                            (∏ sp : Fin (2 * R),
                              pfaffianList (cauchyPairEntry t)
                                (cauchyVerts
                                  (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                                    else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                                  (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩
                                    else ⟨(I_A w).1 sp, by simp [hw]⟩)))
                          else 0)
                      else 0)
                  else 0
            else 0) ∧
    -- (5c) Chunk-splitting bijection on twin-parity `StrictPartPow` + Cauchy–Schwarz bounds
    ((∀ (M_ch r₀ E : ℕ), 1 ≤ M_ch → 1 ≤ r₀ →
        ∃ eChunk :
          { F : StrictPartPow (2 * (M_ch * r₀)) E //
              ∀ r : Fin (M_ch * r₀),
                (∑ i ∈ F.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                (∑ i ∈ F.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 } ≃
          Σ e : { e : Fin M_ch → Fin (E + 1) // (∑ j : Fin M_ch, (e j).1) = E },
            ∀ j : Fin M_ch,
              { F_j : StrictPartPow (2 * r₀) (e.1 j).1 //
                  ∀ r : Fin r₀,
                    (∑ i ∈ F_j.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                    (∑ i ∈ F_j.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 },
          ∀ (F : { F : StrictPartPow (2 * (M_ch * r₀)) E //
              ∀ r : Fin (M_ch * r₀),
                (∑ i ∈ F.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                (∑ i ∈ F.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 })
            (j : Fin M_ch) (sp : Fin (2 * r₀)),
            ((eChunk F).2 j).1.1 sp =
              F.1.1 ⟨j.1 * (2 * r₀) + sp.1, by
                have hj := j.2; have hsp := sp.2
                have h2 : 2 * (M_ch * r₀) = M_ch * (2 * r₀) := by ring
                rw [h2]
                calc j.1 * (2 * r₀) + sp.1 < j.1 * (2 * r₀) + (2 * r₀) := Nat.add_lt_add_left hsp _
                  _ = (j.1 + 1) * (2 * r₀) := by ring
                  _ ≤ M_ch * (2 * r₀) := Nat.mul_le_mul_right _ hj⟩) ∧
     (∀ {ι : Type} (s : Finset ι) (a : ι → ℕ),
        (∑ i ∈ s, a i) ^ 2 ≤ s.card * ∑ i ∈ s, (a i) ^ 2) ∧
     (∀ {ι : Type} (s : Finset ι) (a : ι → ℝ), (∀ i ∈ s, 0 ≤ a i) →
        (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2) ∧
     (∀ (M r E : ℕ) (e : Fin M → ℕ), (∑ j : Fin M, e j) = E →
        (∑ j : Fin M, Nat.sqrt (r * e j)) ≤ Nat.sqrt (M * r * E))) :=
  ⟨SimpleOmega94.LocalConcStep5.part5a_departure,
   SimpleOmega94.LocalConcStep5.part5b_seam_crossing,
   ⟨SimpleOmega94.LocalConcStep5.part5c_chunk_equiv,
    SimpleOmega94.LocalConcStep5.part5c_cs_nat,
    SimpleOmega94.LocalConcStep5.part5c_cs_real,
    SimpleOmega94.LocalConcStep5.part5c_sqrt_sum⟩⟩
