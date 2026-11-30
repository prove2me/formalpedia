-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Trace.low_guess_batch_regions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:36:57.559148+00:00
-- url     : https://prove2.me/submissions/96f2d25a-1a49-4f02-9536-14bf84aa6415

import Theorems.hex_d0.hex_d8.Thm_ChenCapacityTerminals_Exact_Trace_missed_optimum_example
import Theorems.hex_20.hex_56.Thm_ChenCapacityTerminals_Exact_Batch_lemma_3_1_one_oracle_call
import Theorems.hex_0a.hex_63.Thm_ChenCapacityTerminals_Exact_redirect_restriction
import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

lemma fb_list_sum {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- the cut of an image set in the matrix network equals the entering capacity -/
lemma fb_bridge {T : Type} [Fintype T] [DecidableEq T] (e : T → ℕ) (he : Function.Injective e)
    (cap : T → T → ℕ) (X : Finset T) :
    cut ⟨univ.image e, (univ : Finset T).toList.flatMap fun u =>
        (univ : Finset T).toList.map fun v => (⟨e u, e v, (cap u v : ℝ)⟩ : Arc)⟩ (X.image e) =
      ((∑ v ∈ X, ∑ u ∈ Xᶜ, cap u v : ℕ) : ℝ) := by
  unfold cut weight
  rw [fb_list_sum]
  simp only [List.map_map, Function.comp_def]
  rw [Finset.sum_map_toList]
  have hmem : ∀ u, e u ∈ X.image e ↔ u ∈ X := fun u => by
    simp only [mem_image]
    exact ⟨fun ⟨w, hw, hwe⟩ => he hwe ▸ hw, fun h => ⟨u, h, rfl⟩⟩
  have hin : ∀ u, e u ∈ univ.image e \ X.image e ↔ u ∉ X := fun u => by
    rw [mem_sdiff, hmem]; simp
  simp only [Finset.sum_map_toList, hin, hmem]
  push_cast
  rw [Finset.sum_comm]
  have hy : ∀ y, (∑ x, if x ∉ X ∧ y ∈ X then ((cap x y : ℕ) : ℝ) else 0) =
      if y ∈ X then ∑ x ∈ Xᶜ, ((cap x y : ℕ) : ℝ) else 0 := by
    intro y
    split_ifs with hyX
    · rw [← Finset.sum_filter]; congr 1; ext x; simp [hyX]
    · simp [hyX]
  simp_rw [hy]
  rw [← Finset.sum_filter]; congr 1; ext x; simp

section
open ChenCapacityTerminals.Exact.Trace

/-- pointwise: a pair vertex in X receives at least its root arc plus 101 if its partner is outside -/
lemma fb_point {P : ℕ} (X : Finset (Trace.TV P)) (i : Fin P) (x : Bool) (hX : Sum.inl false ∉ X) :
    (cap (Sum.inl false) (Sum.inr (i, x)) : ℤ) + (if Sum.inr (i, !x) ∈ X then 0 else 101) ≤
      ∑ u ∈ Xᶜ, (cap u (Sum.inr (i, x)) : ℤ) := by
  have hr : Sum.inl false ∈ Xᶜ := mem_compl.2 hX
  by_cases hp : (Sum.inr (i, !x) : TV P) ∈ X
  · rw [if_pos hp, add_zero]
    exact single_le_sum (f := fun u => (cap u (Sum.inr (i, x)) : ℤ)) (fun _ _ => Nat.cast_nonneg _) hr
  · rw [if_neg hp]
    have hp' : (Sum.inr (i, !x) : TV P) ∈ Xᶜ := mem_compl.2 hp
    have hne : (Sum.inl false : TV P) ≠ Sum.inr (i, !x) := by simp
    have := sum_le_sum_of_subset_of_nonneg (f := fun u => (cap u (Sum.inr (i, x)) : ℤ))
      (show ({Sum.inl false, Sum.inr (i, !x)} : Finset (TV P)) ⊆ Xᶜ by
        intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
      (fun _ _ _ => Nat.cast_nonneg _)
    rw [sum_pair hne] at this
    have hc : (cap (Sum.inr (i, !x)) (Sum.inr (i, x)) : ℤ) = 101 := by
      rw [cap_pair]; cases x <;> simp
    linarith

/-- the general Lemma 3.1 objective at U = 16 for a group J' of pair vertices -/
lemma lo_obj {P : ℕ} (X J' : Finset (TV P)) (hX : ∀ v ∈ X, v.isRight) (hJ : ∀ v ∈ J', v.isRight) :
    let t : Fin P → Bool → ℤ := fun j x => if Sum.inr (j, x) ∈ J' then 1 else 0
    let meets : Fin P → Prop := fun j => Sum.inr (j, true) ∈ J' ∧ Sum.inr (j, false) ∈ J'
    let m : Fin P → ℤ := fun j => if meets j then -15 else 0
    ∑ j, m j ≤ (enter X : ℤ) - 16 * (J' ∩ X).card ∧
    ((enter X : ℤ) - 16 * (J' ∩ X).card = ∑ j, m j → ∀ j x, (Sum.inr (j, x) ∈ X ↔ meets j)) ∧
    ((enter ((univ.filter meets).biUnion fun i => ({Sum.inr (i, true), Sum.inr (i, false)} : Finset (TV P))) : ℤ) -
      16 * (J' ∩ (univ.filter meets).biUnion fun i =>
        ({Sum.inr (i, true), Sum.inr (i, false)} : Finset (TV P))).card = ∑ j, m j) := by
  intro t meets m
  have hr : (Sum.inl false : TV P) ∉ X := fun h => by simpa using hX _ h
  have hh : (Sum.inl true : TV P) ∉ X := fun h => by simpa using hX _ h
  have hsplitG : ∀ (Y : Finset (TV P)), (∀ v ∈ Y, v.isRight) → ∀ F : TV P → ℤ, ∑ v ∈ Y, F v =
      ∑ i : Fin P, ((if Sum.inr (i, true) ∈ Y then F (Sum.inr (i, true)) else 0) +
        (if Sum.inr (i, false) ∈ Y then F (Sum.inr (i, false)) else 0)) := by
    intro Y hY F
    have hr' : (Sum.inl false : TV P) ∉ Y := fun h => by simpa using hY _ h
    have hh' : (Sum.inl true : TV P) ∉ Y := fun h => by simpa using hY _ h
    rw [show ∑ v ∈ Y, F v = ∑ v, if v ∈ Y then F v else 0 by
      rw [← Finset.sum_filter]; congr 1; ext v; simp]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hr', hh', if_false, add_zero, zero_add]
  have hcard : ∀ Y : Finset (TV P), ((J' ∩ Y).card : ℤ) = ∑ v ∈ Y, (if v ∈ J' then 1 else 0) := by
    intro Y
    rw [inter_comm, ← filter_mem_eq_inter, card_filter]; push_cast; rfl
  have hobj : ∀ Y : Finset (TV P), (enter Y : ℤ) - 16 * (J' ∩ Y).card =
      ∑ v ∈ Y, ((∑ u ∈ Yᶜ, (cap u v : ℤ)) - 16 * (if v ∈ J' then 1 else 0)) := by
    intro Y
    rw [hcard]; unfold enter; push_cast
    rw [sum_sub_distrib, mul_sum]
  -- per-pair lower bound k j and its relation with m j
  let k : Fin P → ℤ := fun j =>
    (if Sum.inr (j, true) ∈ X then 17 + (if Sum.inr (j, false) ∈ X then 0 else 101) - 16 * t j true else 0) +
    (if Sum.inr (j, false) ∈ X then (if Sum.inr (j, true) ∈ X then 0 else 101) - 16 * t j false else 0)
  have hkm : ∀ j, m j ≤ k j := by
    intro j
    simp only [m, k, meets, t]
    by_cases ha : Sum.inr (j, true) ∈ X <;> by_cases hb : Sum.inr (j, false) ∈ X <;>
      by_cases ta : Sum.inr (j, true) ∈ J' <;> by_cases tb : Sum.inr (j, false) ∈ J' <;>
      simp only [ha, hb, ta, tb, if_true, if_false, and_true, true_and, and_false, false_and] <;> norm_num
  have hkm_eq : ∀ j, k j = m j → ∀ x, (Sum.inr (j, x) ∈ X ↔ meets j) := by
    intro j h
    suffices hs : (Sum.inr (j, true) ∈ X ↔ meets j) ∧ (Sum.inr (j, false) ∈ X ↔ meets j) by
      intro x; cases x
      · exact hs.2
      · exact hs.1
    simp only [m, k, meets, t] at h ⊢
    by_cases ha : Sum.inr (j, true) ∈ X <;> by_cases hb : Sum.inr (j, false) ∈ X <;>
      by_cases ta : Sum.inr (j, true) ∈ J' <;> by_cases tb : Sum.inr (j, false) ∈ J' <;>
      simp only [ha, hb, ta, tb, if_true, if_false, and_true, true_and, and_false, false_and,
        iff_true, iff_false, not_true_eq_false, not_false_eq_true] at h ⊢ <;>
      (try norm_num at h) <;> (try norm_num)
  have hk : ∑ j, k j ≤ (enter X : ℤ) - 16 * (J' ∩ X).card := by
    rw [hobj, hsplitG X hX]
    apply sum_le_sum
    intro i _
    have ha := fb_point X i true hr
    have hb := fb_point X i false hr
    simp only [Bool.not_true, Bool.not_false, cap_r_a, cap_r_b, Nat.cast_ofNat, Nat.cast_zero] at ha hb
    simp only [k, t]
    split_ifs at ha hb ⊢ <;> linarith
  refine ⟨le_trans (sum_le_sum fun j _ => hkm j) hk, fun heq j x => ?_, ?_⟩
  · have hle : ∑ j, k j ≤ ∑ j, m j := heq ▸ hk
    have hall := (Finset.sum_eq_sum_iff_of_le (fun j (_ : j ∈ (univ : Finset (Fin P))) => hkm j)).1
      (le_antisymm (sum_le_sum fun j _ => hkm j) hle)
    exact hkm_eq j (hall j (mem_univ j)).symm x
  · obtain ⟨-, hunion, -, -, -, -, -⟩ := ChenCapacityTerminals.Exact.Trace.missed_optimum_example P
    set S := univ.filter meets
    set Xs := S.biUnion fun i => ({Sum.inr (i, true), Sum.inr (i, false)} : Finset (TV P))
    have hXsright : ∀ v ∈ Xs, v.isRight := by
      intro v hv
      simp only [Xs, mem_biUnion, mem_insert, mem_singleton] at hv
      obtain ⟨i, -, h | h⟩ := hv <;> rw [h] <;> rfl
    have hmemXs : ∀ j x, Sum.inr (j, x) ∈ Xs ↔ meets j := by
      intro j x
      simp only [Xs, S, mem_biUnion, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
        Sum.inr.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨i, hi, h⟩
        rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hi
      · intro h; exact ⟨j, h, by cases x <;> simp⟩
    have hJX : J' ∩ Xs = Xs := by
      apply inter_eq_right.2
      intro v hv
      rcases v with b | ⟨j, x⟩
      · simpa using hXsright _ hv
      · have := (hmemXs j x).1 hv
        cases x
        · exact this.2
        · exact this.1
    have hXcard : ((Xs.card : ℕ) : ℤ) = 2 * (S.card : ℤ) := by
      have := hsplitG Xs hXsright (fun _ => 1)
      simp only [sum_const, nsmul_eq_mul, mul_one] at this
      rw [this]
      have : ∀ j, ((if Sum.inr (j, true) ∈ Xs then (1 : ℤ) else 0) + (if Sum.inr (j, false) ∈ Xs then 1 else 0)) =
          if meets j then 2 else 0 := by
        intro j
        by_cases h : meets j
        · have h1 := (hmemXs j true).2 h
          have h2 := (hmemXs j false).2 h
          simp only [h1, h2, h, if_true]; norm_num
        · have h1 : Sum.inr (j, true) ∉ Xs := fun hh => h ((hmemXs j true).1 hh)
          have h2 : Sum.inr (j, false) ∉ Xs := fun hh => h ((hmemXs j false).1 hh)
          simp only [h1, h2, h, if_false]; norm_num
      simp only [this]
      rw [← sum_filter]; simp [S, mul_comm]
    have hm : ∑ j, m j = -15 * (S.card : ℤ) := by
      simp only [m]
      rw [← sum_filter]; simp [S, mul_comm]
    rw [hunion S, hJX, hm, hXcard]; push_cast; ring

end

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (P : ℕ)
    (z : ℕ) (hz : 2 * P + 2 ≤ z) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i (so both labels of pair i have n / 2 = i + 1)
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- pin h: identify {r, h} to the root; C is the set of remaining labels
    let C : Finset ℕ := G.vertices \ {0, 1}
    let R : Network := ⟨insert 0 C, (G.arcs.filter (fun a => a.head ∈ C)).map
        (fun a => ⟨if a.tail ∈ C then a.tail else 0, a.head, a.capacity⟩)⟩
    -- at the guess L = 8, U = 2L = 16 ≤ λ = 17: the Lemma 3.1 region of a group J is the union of
    -- the pairs lying wholly inside J ...
    (∀ J ⊆ C, (O ⟨enclosureNetwork R J 16 z, 0, z⟩).shore.erase z =
      C.filter fun n => ∀ m ∈ C, m / 2 = n / 2 → m ∈ J) ∧
    -- ... so every single-label leaf returns the empty region and reports no cut below U
    (∀ n ∈ C, (O ⟨enclosureNetwork R {n} 16 z, 0, z⟩).shore.erase z = ∅) := by
  intro e G C R
  have he : Function.Injective e := by
    intro x y hxy
    rcases x with x | ⟨i, x⟩ <;> rcases y with y | ⟨j, y⟩ <;>
      simp only [e, Sum.elim_inl, Sum.elim_inr] at hxy
    · cases x <;> cases y <;> simp_all
    · cases x <;> split_ifs at hxy <;> omega
    · cases y <;> split_ifs at hxy <;> omega
    · have : (i : ℕ) = j ∧ x = y := by
        cases x <;> cases y <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxy <;>
          first | exact ⟨by omega, rfl⟩ | (exfalso; omega)
      rw [Fin.ext this.1, this.2]
  have hbr := fb_bridge e he Trace.cap
  have hV : G.Valid := by
    intro a ha
    simp only [G, List.mem_flatMap, List.mem_map, Finset.mem_toList, mem_univ, true_and] at ha
    obtain ⟨u, v, rfl⟩ := ha
    exact ⟨mem_image_of_mem e (mem_univ u), mem_image_of_mem e (mem_univ v), Nat.cast_nonneg _⟩
  let Pv : Finset (Trace.TV P) := (univ : Finset (Fin P × Bool)).image Sum.inr
  have he0 : ∀ v, e v = 0 ↔ v = Sum.inl false := by
    intro v; rcases v with b | ⟨i, x⟩
    · cases b <;> simp [e]
    · cases x <;> simp [e]
  have he1 : ∀ v, e v = 1 ↔ v = Sum.inl true := by
    intro v; rcases v with b | ⟨i, x⟩
    · cases b <;> simp [e]
    · cases x <;> simp [e] <;> omega
  have hCimg : C = Pv.image e := by
    ext n
    simp only [C, G, mem_sdiff, mem_image, mem_univ, true_and, mem_insert, mem_singleton, Pv]
    constructor
    · rintro ⟨⟨v, rfl⟩, hn⟩
      rcases v with b | p
      · exfalso; cases b
        · exact hn (Or.inl (by simp [e]))
        · exact hn (Or.inr (by simp [e]))
      · exact ⟨Sum.inr p, ⟨p, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨p, rfl⟩, rfl⟩
      refine ⟨⟨_, rfl⟩, ?_⟩
      rintro (h | h)
      · exact absurd ((he0 _).1 h) (by simp)
      · exact absurd ((he1 _).1 h) (by simp)
  have h0C : (0 : ℕ) ∉ C := by simp [C]
  obtain ⟨hres, -, -⟩ := ChenCapacityTerminals.Exact.redirect_restriction G 0 C (fun _ => 0) hV h0C
  have hres' : ∀ X ⊆ C, cut R X = cut G X := hres
  have hRV : R.Valid := by
    intro a ha
    simp only [R, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha
    obtain ⟨a', ⟨ha'G, ha'C⟩, rfl⟩ := ha
    refine ⟨?_, mem_insert_of_mem ha'C, (hV a' ha'G).2.2⟩
    split_ifs with h
    · exact mem_insert_of_mem h
    · exact mem_insert_self _ _
  have hRverts : R.vertices \ {0} = C := by
    ext n; simp only [R, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h | h, hn⟩
      · exact absurd h hn
      · exact h
    · intro h; exact ⟨Or.inr h, fun h0 => h0C (h0 ▸ h)⟩
  have hzR : z ∉ R.vertices := by
    intro h
    rcases mem_insert.1 h with h | h
    · omega
    · have hv := (mem_sdiff.1 h).1
      obtain ⟨v, -, hv⟩ := mem_image.1 hv
      have : e v < 2 * P + 2 := by
        rcases v with b | ⟨i, x⟩
        · cases b <;> simp [e]
        · have := i.isLt; cases x <;> simp [e] <;> omega
      omega
  -- every subset of C is the image of its preimage among the pair vertices
  have hpre : ∀ X ⊆ C, X = (Pv.filter fun v => e v ∈ X).image e := by
    intro X hX
    ext n
    constructor
    · intro hn
      have := hX hn
      rw [hCimg] at this
      obtain ⟨v, hv, rfl⟩ := mem_image.1 this
      exact mem_image.2 ⟨v, mem_filter.2 ⟨hv, hn⟩, rfl⟩
    · intro hn
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hn
      exact (mem_filter.1 hv).2
  have hright : ∀ X : Finset ℕ, ∀ v ∈ Pv.filter fun v => e v ∈ X, v.isRight := by
    intro X v hv
    obtain ⟨p, -, rfl⟩ := mem_image.1 (mem_filter.1 hv).1
    rfl
  have hcutX : ∀ X ⊆ C, cut R X = ((Trace.enter (Pv.filter fun v => e v ∈ X) : ℕ) : ℝ) := by
    intro X hX
    rw [hres' X hX]
    conv_lhs => rw [hpre X hX]
    rw [hbr]; rfl
  have hediv : ∀ (j : Fin P) (x : Bool), e (Sum.inr (j, x)) / 2 = (j : ℕ) + 1 := by
    intro j x; cases x <;> simp [e] <;> omega
  have hPv : ∀ (j : Fin P) (x : Bool), (Sum.inr (j, x) : Trace.TV P) ∈ Pv :=
    fun j x => mem_image_of_mem _ (mem_univ _)
  have heC : ∀ (j : Fin P) (x : Bool), e (Sum.inr (j, x)) ∈ C := by
    intro j x; rw [hCimg]; exact mem_image_of_mem _ (hPv j x)
  have hregion : ∀ J ⊆ C, (O ⟨enclosureNetwork R J 16 z, 0, z⟩).shore.erase z =
      C.filter fun n => ∀ m ∈ C, m / 2 = n / 2 → m ∈ J := by
    intro J hJC
    set J' := Pv.filter fun v => e v ∈ J with hJ'
    have hJimg : J = J'.image e := hpre J hJC
    have hobj : ∀ X ⊆ C, enclosureObjective R J X 16 =
        (((Trace.enter (Pv.filter fun v => e v ∈ X) : ℤ) -
          16 * (J' ∩ Pv.filter fun v => e v ∈ X).card : ℤ) : ℝ) := by
      intro X hX
      unfold enclosureObjective
      rw [hcutX X hX]
      have hc : (J ∩ X).card = (J' ∩ Pv.filter fun v => e v ∈ X).card := by
        conv_lhs => rw [hJimg, hpre X hX]
        rw [← image_inter_of_injOn _ _ he.injOn, card_image_of_injective _ he]
      rw [hc]; push_cast; ring
    set T := C.filter fun n => ∀ m ∈ C, m / 2 = n / 2 → m ∈ J with hT
    have hTC : T ⊆ C := filter_subset _ _
    have hJright : ∀ v ∈ J', v.isRight := hright J
    have hmemT : ∀ (j : Fin P) (x : Bool), Sum.inr (j, x) ∈ (Pv.filter fun v => e v ∈ T) ↔
        (Sum.inr (j, true) ∈ J' ∧ Sum.inr (j, false) ∈ J') := by
      intro j x
      simp only [mem_filter, hT, hPv, true_and, heC j x, hJ']
      constructor
      · intro h
        exact ⟨h _ (heC j true) (by rw [hediv, hediv]), h _ (heC j false) (by rw [hediv, hediv])⟩
      · rintro ⟨ha, hb⟩ m hm hdiv
        have hm' := hm
        rw [hCimg] at hm'
        obtain ⟨w, hw, rfl⟩ := mem_image.1 hm'
        obtain ⟨⟨k, y⟩, -, rfl⟩ := mem_image.1 hw
        rw [hediv, hediv] at hdiv
        have hk : k = j := Fin.ext (by omega)
        subst hk
        cases y
        · exact hb
        · exact ha
    have hJ : J ⊆ R.vertices \ {0} := by rw [hRverts]; exact hJC
    obtain ⟨-, hEnc, -⟩ := ChenCapacityTerminals.Exact.Batch.lemma_3_1_one_oracle_call O hO R hRV 0
      (mem_insert_self _ _) J hJ 16 (by norm_num) z hzR (fun _ => 0)
    set B := (O ⟨enclosureNetwork R J 16 z, 0, z⟩).shore.erase z with hBdef
    have hBC : B ⊆ C := by rw [← hRverts]; exact hEnc.1
    have hle : enclosureObjective R J B 16 ≤ enclosureObjective R J T 16 :=
      hEnc.2 _ (by rw [hRverts]; exact hTC)
    rw [hobj B hBC, hobj T hTC] at hle
    obtain ⟨hlowB, heqB, -⟩ := lo_obj (Pv.filter fun v => e v ∈ B) J' (hright B) hJright
    obtain ⟨-, -, hTval⟩ := lo_obj (Pv.filter fun v => e v ∈ T) J' (hright T) hJright
    have hTset : (Pv.filter fun v => e v ∈ T) = (univ.filter fun j : Fin P =>
        Sum.inr (j, true) ∈ J' ∧ Sum.inr (j, false) ∈ J').biUnion fun i =>
          ({Sum.inr (i, true), Sum.inr (i, false)} : Finset (Trace.TV P)) := by
      ext v
      rcases v with b | ⟨j, x⟩
      · constructor
        · intro hv; simpa using hright T _ hv
        · intro hv; simp at hv
      · rw [hmemT]
        simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
          Sum.inr.injEq, Prod.mk.injEq]
        constructor
        · intro h; exact ⟨j, h, by cases x <;> simp⟩
        · rintro ⟨k, hk, h⟩
          rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hk
    have hTobj := hTval
    rw [← hTset] at hTobj
    have hEq : ((Trace.enter (Pv.filter fun v => e v ∈ B) : ℤ) -
        16 * (J' ∩ Pv.filter fun v => e v ∈ B).card) =
        ∑ j : Fin P, (if (Sum.inr (j, true) ∈ J' ∧ Sum.inr (j, false) ∈ J') then (-15 : ℤ) else 0) := by
      apply le_antisymm
      · have h1 : ((((Trace.enter (Pv.filter fun v => e v ∈ B) : ℤ) -
            16 * (J' ∩ Pv.filter fun v => e v ∈ B).card) : ℤ) : ℝ) ≤
            ((((Trace.enter (Pv.filter fun v => e v ∈ T) : ℤ) -
            16 * (J' ∩ Pv.filter fun v => e v ∈ T).card) : ℤ) : ℝ) := hle
        have h2 := Int.cast_le.mp h1
        rw [hTobj] at h2
        exact h2
      · exact hlowB
    have hmemB := heqB hEq
    have hBT : (Pv.filter fun v => e v ∈ B) = (Pv.filter fun v => e v ∈ T) := by
      ext v
      rcases v with b | ⟨j, x⟩
      · constructor
        · intro hv; simpa using hright B _ hv
        · intro hv; simpa using hright T _ hv
      · rw [hmemB j x, hmemT j x]
    rw [hpre B hBC, hBT, ← hpre T hTC]
  refine ⟨hregion, fun n hnC => ?_⟩
  rw [hregion {n} (singleton_subset_iff.2 hnC)]
  rw [Finset.eq_empty_iff_forall_notMem]
  intro m hm
  obtain ⟨hmC, hall⟩ := mem_filter.1 hm
  -- the pair of m has two distinct labels, which cannot both equal n
  have hm' := hmC
  rw [hCimg] at hm'
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hm'
  obtain ⟨⟨k, y⟩, -, rfl⟩ := mem_image.1 hw
  have h1 := hall _ (heC k true) (by rw [hediv, hediv])
  have h2 := hall _ (heC k false) (by rw [hediv, hediv])
  rw [mem_singleton] at h1 h2
  have := he (h1.trans h2.symm)
  simp at this
