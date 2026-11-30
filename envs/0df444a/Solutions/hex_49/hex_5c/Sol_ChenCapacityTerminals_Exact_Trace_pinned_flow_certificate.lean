-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Trace.pinned_flow_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:01:32.226771+00:00
-- url     : https://prove2.me/submissions/040425ce-2bd5-421c-ac9a-dd0138315afe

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

end

theorem solution (P : ℕ) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- pin h: identify {r, h} to the root 0; C is the set of remaining labels
    let C : Finset ℕ := G.vertices \ {0, 1}
    let R : Network := ⟨insert 0 C, (G.arcs.filter (fun a => a.head ∈ C)).map
        (fun a => ⟨if a.tail ∈ C then a.tail else 0, a.head, a.capacity⟩)⟩
    -- indegree-plus-one masses: 3 at a_i (even labels), 2 at b_i (odd labels)
    let bm : ℕ → ℕ := fun n => if n % 2 = 0 then 3 else 2
    -- the certificate: the root sends 17 into each a_i, and a_i forwards 34/5 to b_i
    let g : ℕ → ℕ → ℝ := fun u v =>
      if u = 0 ∧ v ∈ C ∧ v % 2 = 0 then 17 else if u ∈ C ∧ u % 2 = 0 ∧ v = u + 1 then 34 / 5 else 0
    -- it respects the pair capacities of the pinned graph ...
    (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight R {u} {v}) ∧
    -- ... and delivers exactly (17/5) b(v) to every remaining vertex
    ∀ v ∈ R.vertices \ {0},
      (R.vertices.sum fun u => g u v) - (R.vertices.sum fun w => g v w) = 17 / 5 * bm v := by
  intro e G C R bm g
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
  have hediv : ∀ (j : Fin P) (y : Bool), e (Sum.inr (j, y)) = 2 + 2 * (j : ℕ) + if y then 0 else 1 := by
    intro j y; rfl
  have heC : ∀ (j : Fin P) (x : Bool), e (Sum.inr (j, x)) ∈ C := by
    intro j x; rw [hCimg]; exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ _))
  -- labels of C
  have hlab : ∀ v ∈ C, ∃ (j : Fin P) (x : Bool), v = e (Sum.inr (j, x)) := by
    intro v hv
    rw [hCimg] at hv
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
    obtain ⟨⟨j, x⟩, -, rfl⟩ := mem_image.1 hw
    exact ⟨j, x, rfl⟩
  -- arcs of R
  have harcR : ∀ (u v : Trace.TV P), e v ∈ C →
      (⟨if e u ∈ C then e u else 0, e v, (Trace.cap u v : ℝ)⟩ : Arc) ∈ R.arcs := by
    intro u v hv
    simp only [R, List.mem_map, List.mem_filter, decide_eq_true_eq]
    refine ⟨⟨e u, e v, (Trace.cap u v : ℝ)⟩, ⟨?_, hv⟩, rfl⟩
    simp only [G, List.mem_flatMap, List.mem_map, Finset.mem_toList, mem_univ, true_and]
    exact ⟨u, v, rfl⟩
  have hwlow : ∀ (a : Arc), a ∈ R.arcs → ∀ u v : ℕ, a.tail = u → a.head = v →
      a.capacity ≤ weight R {u} {v} := by
    intro a ha u v hu hv
    unfold weight
    have hmem : (if a.tail ∈ ({u} : Finset ℕ) ∧ a.head ∈ ({v} : Finset ℕ) then a.capacity else 0) ∈
        R.arcs.map (fun e => if e.tail ∈ ({u} : Finset ℕ) ∧ e.head ∈ ({v} : Finset ℕ) then e.capacity else 0) :=
      List.mem_map_of_mem ha
    have hle := List.single_le_sum (fun x hx => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      split_ifs
      · exact (hRV b hb).2.2
      · exact le_refl 0) _ hmem
    rw [if_pos ⟨by simp [hu], by simp [hv]⟩] at hle
    exact hle
  have hw0 : ∀ u v, 0 ≤ weight R {u} {v} := by
    intro u v
    unfold weight
    apply List.sum_nonneg
    intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    split_ifs
    · exact (hRV b hb).2.2
    · exact le_refl 0
  have hpar : ∀ (j : Fin P) (x : Bool), (e (Sum.inr (j, x)) % 2 = 0 ↔ x = true) := by
    intro j x; cases x <;> simp [e] <;> omega
  have h0C : (0 : ℕ) ∉ C := by simp [C]
  refine ⟨fun u v => ⟨?_, ?_⟩, fun v hv => ?_⟩
  · simp only [g]; split_ifs <;> norm_num
  · simp only [g]
    split_ifs with h1 h2
    · obtain ⟨rfl, hvC, hev⟩ := h1
      obtain ⟨j, x, rfl⟩ := hlab v hvC
      have hx := (hpar j x).1 hev
      subst hx
      have := hwlow _ (harcR (Sum.inl false) (Sum.inr (j, true)) hvC) 0 (e (Sum.inr (j, true)))
        (by simp [e, h0C]) rfl
      simpa using this
    · obtain ⟨huC, hev, rfl⟩ := h2
      obtain ⟨j, x, rfl⟩ := hlab u huC
      have hx := (hpar j x).1 hev
      subst hx
      have hpartner : e (Sum.inr (j, false)) = e (Sum.inr (j, true)) + 1 := by simp [e] <;> omega
      have := hwlow _ (harcR (Sum.inr (j, true)) (Sum.inr (j, false)) (heC j false))
        (e (Sum.inr (j, true))) (e (Sum.inr (j, true)) + 1) (by simp [heC j true]) hpartner
      norm_num at this
      linarith
    · exact hw0 u v
  · have hvC : v ∈ C := hRverts ▸ hv
    have hv0 : v ≠ 0 := fun h => h0C (h ▸ hvC)
    obtain ⟨j, x, rfl⟩ := hlab v hvC
    have hRv : R.vertices = insert 0 C := rfl
    cases x
    · -- v = b_j (odd): inflow 34/5 from a_j, no outflow
      have hodd : ¬ e (Sum.inr (j, false)) % 2 = 0 := fun h => by simpa using (hpar j false).1 h
      have hpartner : e (Sum.inr (j, false)) = e (Sum.inr (j, true)) + 1 := by simp [e] <;> omega
      have hin : (R.vertices.sum fun u => g u (e (Sum.inr (j, false)))) = 34 / 5 := by
        rw [Finset.sum_eq_single_of_mem (e (Sum.inr (j, true))) (by rw [hRv]; exact mem_insert_of_mem (heC j true))]
        · simp only [g]
          rw [if_neg (fun h => hodd h.2.2), if_pos ⟨heC j true, (hpar j true).2 rfl, hpartner⟩]
        · intro u _ hu
          simp only [g]
          rw [if_neg (fun h => hodd h.2.2), if_neg]
          rintro ⟨-, -, h⟩
          exact hu (by omega)
      have hout : (R.vertices.sum fun w => g (e (Sum.inr (j, false))) w) = 0 := by
        apply Finset.sum_eq_zero
        intro w _
        simp only [g]
        rw [if_neg (fun h => hv0 h.1), if_neg (fun h => hodd h.2.1)]
      rw [hin, hout]
      simp only [bm, if_neg hodd]
      norm_num
    · -- v = a_j (even): inflow 17 from the root, outflow 34/5 to b_j
      have hev : e (Sum.inr (j, true)) % 2 = 0 := (hpar j true).2 rfl
      have hpartner : e (Sum.inr (j, false)) = e (Sum.inr (j, true)) + 1 := by simp [e] <;> omega
      have hin : (R.vertices.sum fun u => g u (e (Sum.inr (j, true)))) = 17 := by
        rw [Finset.sum_eq_single_of_mem 0 (by rw [hRv]; exact mem_insert_self _ _)]
        · simp [g, heC j true, hev]
        · intro u _ hu
          simp only [g]
          rw [if_neg (fun h => hu h.1), if_neg]
          rintro ⟨-, hue, h⟩
          omega
      have hout : (R.vertices.sum fun w => g (e (Sum.inr (j, true))) w) = 34 / 5 := by
        rw [Finset.sum_eq_single_of_mem (e (Sum.inr (j, true)) + 1)
          (by rw [hRv, ← hpartner]; exact mem_insert_of_mem (heC j false))]
        · simp [g, hv0, heC j true, hev]
        · intro w _ hw
          simp only [g]
          rw [if_neg (fun h => hv0 h.1), if_neg]
          rintro ⟨-, -, h⟩
          exact hw h
      rw [hin, hout]
      simp only [bm, if_pos hev]
      norm_num
