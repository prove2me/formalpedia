-- Prove2me | solution 1 for DeliberationMatching.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:17:15.952224+00:00
-- url     : https://prove2.me/submissions/2104905f-6cf6-4581-b36d-ec727ba17567

import Mathlib
import Definitions.hex_9f.hex_90.Def_DeliberationMatching_FractionalScore

set_option autoImplicit false

open DeliberationMatching

open PctDistortion

private lemma max_exists {V C : Type} [Fintype V] (E : Election V C) (A B : C) :
    ∃ M, IsMaxMatching E A B M := by
  classical
  let S := prefSet E A B
  let T := prefSet E B A
  let k := min S.card T.card
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (show Fintype.card (Fin k) ≤ S.card by rw [Fintype.card_fin]; exact min_le_left _ _)
  obtain ⟨g, hg⟩ := Function.Embedding.exists_of_card_le_finset
    (show Fintype.card (Fin k) ≤ T.card by rw [Fintype.card_fin]; exact min_le_right _ _)
  let e : Fin k → V × V := fun i => (f i, g i)
  have he : Function.Injective e := fun i j hij => f.injective (congrArg Prod.fst hij)
  refine ⟨Finset.univ.image e, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    have ha : f i ∈ S := hf ⟨i, rfl⟩
    have hb : g i ∈ T := hg ⟨i, rfl⟩
    exact ⟨Finset.mem_univ _, Finset.mem_univ _, (Finset.mem_filter.mp ha).2,
      (Finset.mem_filter.mp hb).2⟩
  · intro p hp q hq h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact congrArg e (f.injective h)
  · intro p hp q hq h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact congrArg e (g.injective h)
  · rw [Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin]
    rfl

open scoped Classical

private lemma frequency_le {V C : Type} [Fintype V] (E : Election V C) (A B : C)
    (p q : V × V) (hp : p ∈ prefSet E A B ×ˢ prefSet E B A)
    (hq : q ∈ prefSet E A B ×ˢ prefSet E B A) :
    ((Finset.univ.filter (fun M : Finset (V × V) => IsMaxMatching E A B M)).filter
      (fun M => p ∈ M)).card ≤
    ((Finset.univ.filter (fun M : Finset (V × V) => IsMaxMatching E A B M)).filter
      (fun M => q ∈ M)).card := by
  classical
  let f := Equiv.swap p.1 q.1
  let g := Equiv.swap p.2 q.2
  let e := Equiv.prodCongr f g
  have swap_mem (s : Finset V) {x y z : V} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
      Equiv.swap x y z ∈ s := by
    by_cases h : z = x
    · simpa [h] using hy
    by_cases h' : z = y
    · simpa [h'] using hx
    rw [Equiv.swap_apply_of_ne_of_ne h h']; exact hz
  obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
  obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hq
  apply Finset.card_le_card_of_injOn (fun M => M.image e) _
    (Finset.image_injective e.injective).injOn
  intro M hm
  obtain ⟨hM, hpM⟩ := Finset.mem_filter.mp hm
  obtain ⟨h, hi, hj, hc⟩ := (Finset.mem_filter.mp hM).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
    Finset.mem_image.mpr ⟨p, hpM, by ext <;> simp [e, f, g]⟩⟩
  refine ⟨?_, ?_, ?_, (Finset.card_image_of_injective _ e.injective).trans hc⟩
  · intro u hu
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨h₁, h₂, ha, hb⟩ := h r hr
    exact ⟨Finset.mem_univ _, Finset.mem_univ _,
      (Finset.mem_filter.mp (swap_mem _ hp₁ hq₁ (Finset.mem_filter.mpr ⟨h₁, ha⟩))).2,
      (Finset.mem_filter.mp (swap_mem _ hp₂ hq₂ (Finset.mem_filter.mpr ⟨h₂, hb⟩))).2⟩
  · intro u hu v hv h'
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
    exact congrArg e (hi _ hr _ hs (f.injective h'))
  · intro u hu v hv h'
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
    exact congrArg e (hj _ hr _ hs (g.injective h'))

set_option maxHeartbeats 700000 in
theorem solution {V C : Type} [Fintype V] (E : Election V C) (D : V ⊕ C → V ⊕ C → ℝ)
    (A B : C) (hAB : A ≠ B) (hne₁ : (prefSet E A B).Nonempty) (hne₂ : (prefSet E B A).Nonempty) :
    (∑ M ∈ Finset.univ.filter (fun M : Finset (V × V) => IsMaxMatching E A B M),
        (matchedAgree D A B M : ℝ)) /
      (Finset.univ.filter (fun M : Finset (V × V) => IsMaxMatching E A B M)).card =
    min ((prefSet E A B).card : ℝ) ((prefSet E B A).card : ℝ) * fracAgree E D A B := by
  classical
  let S := prefSet E A B
  let T := prefSet E B A
  let P := S ×ˢ T
  let L := Finset.univ.filter (fun M : Finset (V × V) => IsMaxMatching E A B M)
  obtain ⟨p, hp⟩ : P.Nonempty := hne₁.product hne₂
  let k := (L.filter fun M => p ∈ M).card
  have hk (q) (hq : q ∈ P) : (L.filter fun M => q ∈ M).card = k :=
    le_antisymm (frequency_le E A B q p hq hp) (frequency_le E A B p q hp hq)
  have total (z : V × V → ℝ) : (∑ M ∈ L, ∑ q ∈ M, z q) = k * ∑ q ∈ P, z q := by
    calc
      _ = ∑ M ∈ L, ∑ q ∈ P, if q ∈ M then z q else 0 := by
        apply Finset.sum_congr rfl
        intro M hM
        have h : M ⊆ P := by
          intro q hq
          obtain ⟨hu, hv, ha, hb⟩ := (Finset.mem_filter.mp hM).2.1 q hq
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hu, ha⟩, Finset.mem_filter.mpr ⟨hv, hb⟩⟩
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr h]
      _ = _ := by
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q hq
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hk q hq]
  have he : (L.card : ℝ) * min (S.card : ℝ) (T.card : ℝ) = k * ((S.card : ℝ) * T.card) := by
    have hh (M) (hM : M ∈ L) : M.card = min S.card T.card := (Finset.mem_filter.mp hM).2.2.2.2
    have ht := total (fun _ => 1)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at ht
    have hf : (∑ M ∈ L, (M.card : ℝ)) = ∑ _ ∈ L, (min (S.card : ℝ) (T.card : ℝ)) := by
      apply Finset.sum_congr rfl
      intro M hM
      rw [hh M hM, Nat.cast_min]
    rw [hf, Finset.sum_const, nsmul_eq_mul] at ht
    simpa [P] using ht
  have hl : (L.card : ℝ) ≠ 0 := by
    obtain ⟨M, hm⟩ := max_exists E A B
    exact_mod_cast (Finset.card_pos.mpr (show L.Nonempty from ⟨M, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hm⟩⟩)).ne'
  have hs : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hne₁).ne'
  have ht : (T.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hne₂).ne'
  let z := fun q : V × V => delibIndicator D A B q.1 q.2
  have hz (M : Finset (V × V)) : (matchedAgree D A B M : ℝ) = ∑ q ∈ M, z q := by
    simp only [matchedAgree, z, delibIndicator, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  simp_rw [hz]
  change (∑ M ∈ L, ∑ q ∈ M, z q) / L.card = min (S.card : ℝ) (T.card : ℝ) *
    ((∑ u ∈ S, ∑ v ∈ T, z (u,v)) / ((S.card : ℝ) * T.card))
  rw [total, ← Finset.sum_product, ← mul_div_assoc, div_eq_div_iff hl (mul_ne_zero hs ht)]
  change (k : ℝ) * (∑ q ∈ P, z q) * ((S.card : ℝ) * T.card) = _
  rw [mul_right_comm, ← he]
  ring
