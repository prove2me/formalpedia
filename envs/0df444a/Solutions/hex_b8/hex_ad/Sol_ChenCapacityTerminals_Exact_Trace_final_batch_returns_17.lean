-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Trace.final_batch_returns_17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:12:51.933066+00:00
-- url     : https://prove2.me/submissions/c6319f1a-d252-46fb-80ba-bef3a7a6eb92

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

/-- per-pair lower bound on the entering capacity of a set of pair vertices -/
lemma sl_lower {P : ℕ} (X : Finset (TV P)) (hX : ∀ v ∈ X, v.isRight) :
    ∑ j : Fin P, ((if Sum.inr (j, true) ∈ X then (17 + (if Sum.inr (j, false) ∈ X then 0 else 101) : ℤ) else 0) +
      (if Sum.inr (j, false) ∈ X then ((if Sum.inr (j, true) ∈ X then 0 else 101) : ℤ) else 0)) ≤
      (enter X : ℤ) := by
  have hr : (Sum.inl false : TV P) ∉ X := fun h => by simpa using hX _ h
  have hh : (Sum.inl true : TV P) ∉ X := fun h => by simpa using hX _ h
  have hsplit : ∀ F : TV P → ℤ, ∑ v ∈ X, F v =
      ∑ i : Fin P, ((if Sum.inr (i, true) ∈ X then F (Sum.inr (i, true)) else 0) +
        (if Sum.inr (i, false) ∈ X then F (Sum.inr (i, false)) else 0)) := by
    intro F
    rw [show ∑ v ∈ X, F v = ∑ v, if v ∈ X then F v else 0 by
      rw [← Finset.sum_filter]; congr 1; ext v; simp]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hr, hh, if_false, add_zero, zero_add]
  have hent : (enter X : ℤ) = ∑ v ∈ X, ∑ u ∈ Xᶜ, (cap u v : ℤ) := by
    unfold enter; push_cast; rfl
  rw [hent, hsplit]
  apply sum_le_sum
  intro i _
  have ha := fb_point X i true hr
  have hb := fb_point X i false hr
  simp only [Bool.not_true, Bool.not_false, cap_r_a, cap_r_b, Nat.cast_ofNat, Nat.cast_zero] at ha hb
  split_ifs at ha hb ⊢ <;> linarith

/-- single-label objective at U = 32: uniquely minimized by the label's pair, value -15 -/
lemma sl_obj {P : ℕ} (X : Finset (TV P)) (hX : ∀ v ∈ X, v.isRight) (i : Fin P) :
    (-15 : ℤ) ≤ (enter X : ℤ) - 32 * (if Sum.inr (i, true) ∈ X then 1 else 0) ∧
    ((enter X : ℤ) - 32 * (if Sum.inr (i, true) ∈ X then 1 else 0) = -15 →
      X = {Sum.inr (i, true), Sum.inr (i, false)}) ∧
    (Sum.inr (i, true) ∈ X → (17 : ℤ) ≤ enter X) := by
  have hlow := sl_lower X hX
  set g : Fin P → ℤ := fun j => (if Sum.inr (j, true) ∈ X then (17 + (if Sum.inr (j, false) ∈ X then 0 else 101) : ℤ) else 0) +
      (if Sum.inr (j, false) ∈ X then ((if Sum.inr (j, true) ∈ X then 0 else 101) : ℤ) else 0) with hg
  have hg0 : ∀ j, 0 ≤ g j := by intro j; simp only [hg]; split_ifs <;> norm_num
  have hsplit : ∑ j, g j = g i + ∑ j ∈ univ.erase i, g j := (add_sum_erase _ _ (mem_univ i)).symm
  have hrest : 0 ≤ ∑ j ∈ univ.erase i, g j := sum_nonneg fun j _ => hg0 j
  have hgi : -15 ≤ g i - 32 * (if Sum.inr (i, true) ∈ X then 1 else 0) := by
    simp only [hg]; split_ifs <;> norm_num
  refine ⟨by linarith, fun heq => ?_, fun ha => ?_⟩
  · have hgi' : g i - 32 * (if Sum.inr (i, true) ∈ X then 1 else 0) = -15 := by linarith
    have hr0 : ∑ j ∈ univ.erase i, g j = 0 := by linarith
    have hj0 := (sum_eq_zero_iff_of_nonneg fun j _ => hg0 j).1 hr0
    have hab : Sum.inr (i, true) ∈ X ∧ Sum.inr (i, false) ∈ X := by
      revert hgi'; simp only [hg]; split_ifs <;> simp_all
    have hout : ∀ j, j ≠ i → ∀ x, Sum.inr (j, x) ∉ X := by
      intro j hj x hx
      have := hj0 j (mem_erase.2 ⟨hj, mem_univ j⟩)
      revert this; simp only [hg]; cases x <;> split_ifs <;> simp_all
    ext v
    rcases v with b | ⟨j, x⟩
    · simp only [mem_insert, mem_singleton, reduceCtorEq, or_self, iff_false]
      intro h; simpa using hX _ h
    · by_cases hj : j = i
      · subst hj; cases x <;> simp [hab.1, hab.2]
      · have := hout j hj x
        simp only [this, false_iff, mem_insert, mem_singleton, Sum.inr.injEq, Prod.mk.injEq]
        tauto
  · have : 17 ≤ g i := by simp only [hg]; split_ifs <;> simp_all
    linarith

end

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (P : ℕ)
    (z : ℕ) (hz : 2 * P + 2 ≤ z) (i : Fin P) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- pin h: identify {r, h} to the root; C is the set of remaining labels
    let C : Finset ℕ := G.vertices \ {0, 1}
    let R : Network := ⟨insert 0 C, (G.arcs.filter (fun a => a.head ∈ C)).map
        (fun a => ⟨if a.tail ∈ C then a.tail else 0, a.head, a.capacity⟩)⟩
    -- a leaf of the final batch: the Lemma 3.1 oracle call for the single label a_i at U = 32
    -- returns the region {a_i, b_i} ...
    (O ⟨enclosureNetwork R {2 + 2 * (i : ℕ)} 32 z, 0, z⟩).shore.erase z =
      {2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} ∧
    -- ... which is a minimum q-to-a_i sink side of the pinned graph, of value 17 < U
    OptimalPair R 0 (2 + 2 * (i : ℕ)) {2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} ∧
    cut R {2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} = 17 := by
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
  have hea : e (Sum.inr (i, true)) = 2 + 2 * (i : ℕ) := by simp [e]
  have heb : e (Sum.inr (i, false)) = 3 + 2 * (i : ℕ) := by simp [e]; omega
  have hpair : ({2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} : Finset ℕ) =
      ({Sum.inr (i, true), Sum.inr (i, false)} : Finset (Trace.TV P)).image e := by
    rw [image_insert, image_singleton, hea, heb]
  have hpairC : ({2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} : Finset ℕ) ⊆ C := by
    rw [hpair, hCimg]
    apply image_subset_image
    intro v hv; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact mem_image_of_mem _ (mem_univ _)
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
  have hmemA : ∀ X : Finset ℕ, (2 + 2 * (i : ℕ) ∈ X ↔ Sum.inr (i, true) ∈ Pv.filter fun v => e v ∈ X) := by
    intro X
    rw [mem_filter, hea]
    exact ⟨fun h => ⟨mem_image_of_mem _ (mem_univ _), h⟩, fun h => h.2⟩
  -- objective and cut of a subset of C through the abstract example
  have hcutX : ∀ X ⊆ C, cut R X = ((Trace.enter (Pv.filter fun v => e v ∈ X) : ℕ) : ℝ) := by
    intro X hX
    rw [hres' X hX]
    conv_lhs => rw [hpre X hX]
    rw [hbr]; rfl
  have hpairPre : (Pv.filter fun v => e v ∈ ({2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} : Finset ℕ)) =
      {Sum.inr (i, true), Sum.inr (i, false)} := by
    have h1 := hpre _ hpairC
    nth_rewrite 1 [hpair] at h1
    exact (image_injective he h1).symm
  have hcut17 : cut R {2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} = 17 := by
    rw [hcutX _ hpairC, hpairPre]
    obtain ⟨-, hunion, -, -, -, -, -⟩ := ChenCapacityTerminals.Exact.Trace.missed_optimum_example P
    have := hunion {i}
    simp only [Trace.enter, singleton_biUnion, card_singleton, mul_one] at this
    unfold Trace.enter
    rw [this]; norm_num
  -- the oracle call
  have hJ : ({2 + 2 * (i : ℕ)} : Finset ℕ) ⊆ R.vertices \ {0} := by
    rw [hRverts]; intro n hn; rw [mem_singleton] at hn; subst hn
    exact hpairC (mem_insert_self _ _)
  obtain ⟨-, hEnc, -⟩ := ChenCapacityTerminals.Exact.Batch.lemma_3_1_one_oracle_call O hO R hRV 0
    (mem_insert_self _ _) {2 + 2 * (i : ℕ)} hJ 32 (by norm_num) z hzR (fun _ => 0)
  set B := (O ⟨enclosureNetwork R {2 + 2 * (i : ℕ)} 32 z, 0, z⟩).shore.erase z with hBdef
  have hBC : B ⊆ C := by rw [← hRverts]; exact hEnc.1
  have hobj : ∀ X ⊆ C, enclosureObjective R {2 + 2 * (i : ℕ)} X 32 =
      (((Trace.enter (Pv.filter fun v => e v ∈ X) : ℤ) - 32 *
        (if Sum.inr (i, true) ∈ Pv.filter (fun v => e v ∈ X) then 1 else 0) : ℤ) : ℝ) := by
    intro X hX
    unfold enclosureObjective
    rw [hcutX X hX]
    have hc : (({2 + 2 * (i : ℕ)} ∩ X).card : ℝ) =
        ((if Sum.inr (i, true) ∈ Pv.filter (fun v => e v ∈ X) then 1 else 0 : ℤ) : ℝ) := by
      by_cases h : 2 + 2 * (i : ℕ) ∈ X
      · rw [if_pos ((hmemA X).1 h), singleton_inter_of_mem h]; simp
      · rw [if_neg (fun h' => h ((hmemA X).2 h')), singleton_inter_of_notMem h]; simp
    rw [hc]; push_cast; ring
  have hle : enclosureObjective R {2 + 2 * (i : ℕ)} B 32 ≤
      enclosureObjective R {2 + 2 * (i : ℕ)} {2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} 32 :=
    hEnc.2 _ (by rw [hRverts]; exact hpairC)
  have hpairObj : enclosureObjective R {2 + 2 * (i : ℕ)} {2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} 32 = -15 := by
    unfold enclosureObjective
    rw [hcut17, singleton_inter_of_mem (mem_insert_self _ _)]
    norm_num
  rw [hpairObj, hobj B hBC] at hle
  obtain ⟨hlow, heq, -⟩ := sl_obj _ (hright B) i
  have hEq : ((Trace.enter (Pv.filter fun v => e v ∈ B) : ℤ) - 32 *
      (if Sum.inr (i, true) ∈ Pv.filter (fun v => e v ∈ B) then 1 else 0)) = -15 := by
    have h1 : ((Trace.enter (Pv.filter fun v => e v ∈ B) : ℤ) - 32 *
      (if Sum.inr (i, true) ∈ Pv.filter (fun v => e v ∈ B) then 1 else 0)) ≤ -15 := by
      exact_mod_cast hle
    exact le_antisymm h1 hlow
  have hBeq : B = {2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} := by
    rw [hpre B hBC, heq hEq, hpair]
  refine ⟨hBeq, ⟨⟨⟨?_, ?_, ?_⟩, mem_insert_self _ _⟩, fun Y hY => ?_⟩, hcut17⟩
  · intro n hn; exact mem_insert_of_mem (hpairC hn)
  · exact insert_nonempty _ _
  · exact fun h => h0C (hpairC h)
  · obtain ⟨⟨hYV, -, hY0⟩, haY⟩ := hY
    have hYC : Y ⊆ C := by
      intro n hn
      have := hYV hn
      simp only [R, mem_insert] at this
      rcases this with h | h
      · exact absurd (h ▸ hn) hY0
      · exact h
    rw [hcut17, hcutX Y hYC]
    obtain ⟨-, -, h17⟩ := sl_obj _ (hright Y) i
    have := h17 ((hmemA Y).1 haY)
    exact_mod_cast this
