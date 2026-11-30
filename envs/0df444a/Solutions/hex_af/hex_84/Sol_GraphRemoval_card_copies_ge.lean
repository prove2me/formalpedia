-- Prove2me | solution 1 for GraphRemoval.card_copies_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:41:08.353465+00:00
-- url     : https://prove2.me/submissions/2b93bc30-e0ce-4594-9748-5a9622287d76

module
public import Mathlib
public import Definitions.hex_cf.hex_86.Def_StabilityLib_CliqueRemoval
public import Definitions.hex_36.hex_a7.Def_RemovalLib_GraphRemoval
public import Theorems.hex_75.hex_7f.Thm_CliqueCounting_card_badVertices_lt


set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open GraphRemoval
namespace GraphRemoval
theorem _root_.solution {α β : Type*} [Fintype β] (L : SimpleGraph β)
    (G : SimpleGraph α) [DecidableRel G.Adj] (s : β → Finset α) {η d : ℝ} (hη : 0 < η)
    (hη₁ : η ≤ 1) (hd : 0 < d) (hd₁ : d ≤ 1) (hηd : 2 * card β * η ≤ d ^ card β)
    (hsize : ∀ x, 4 * card β ≤ d ^ card β * #(s x))
    (hs : ∀ x y, L.Adj x y → ∀ A ⊆ s x, ∀ B ⊆ s y, η * #(s x) ≤ #A → η * #(s y) ≤ #B →
      d ≤ G.edgeDensity A B) :
    (d ^ card β / 4) ^ card β * ∏ x, (#(s x) : ℝ) ≤
      Nat.card {f : β ↪ α // (∀ x, f x ∈ s x) ∧ ∀ x y, L.Adj x y → G.Adj (f x) (f y)} := by
  classical
  set k := card β with hk
  set D : ℝ := d ^ k with hD_def
  have hfin : Finite {f : β ↪ α // (∀ x, f x ∈ s x) ∧ ∀ x y, L.Adj x y → G.Adj (f x) (f y)} := by
    refine Finite.of_injective (β := ↥(Fintype.piFinset s))
      (fun p => ⟨⇑p.1, Fintype.mem_piFinset.2 p.2.1⟩) ?_
    intro p q h
    exact Subtype.ext (DFunLike.coe_injective (congrArg Subtype.val h))
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have hk0 : k = 0 := Fintype.card_eq_zero
    have hne : Nonempty {f : β ↪ α // (∀ x, f x ∈ s x) ∧ ∀ x y, L.Adj x y → G.Adj (f x) (f y)} :=
      ⟨⟨Function.Embedding.ofIsEmpty, fun a => isEmptyElim a, fun a => isEmptyElim a⟩⟩
    simp only [hk0, pow_zero, univ_eq_empty, Finset.prod_empty]
    exact_mod_cast Nat.card_pos
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Fintype.card_pos
  have hDpos : 0 < D := pow_pos hd _
  obtain ⟨a₀, -⟩ : (s hβ.some).Nonempty := by
    rw [← Finset.card_pos]
    by_contra h
    have := hsize hβ.some
    rw [Nat.eq_zero_of_not_pos h] at this
    simp at this
    linarith
  let Cand : (β → α) → Finset β → β → Finset α := fun f S y =>
    {w ∈ s y | ∀ z ∈ S, L.Adj z y → G.Adj (f z) w}
  let Good : Finset β → Finset (β → α) := fun S =>
    {f ∈ Fintype.piFinset (fun y => if y ∈ S then s y else {a₀}) | Set.InjOn f S ∧
      (∀ x ∈ S, ∀ y ∈ S, L.Adj x y → G.Adj (f x) (f y)) ∧
      ∀ y ∉ S, d ^ #S * #(s y) ≤ #(Cand f S y)}
  have key : ∀ S, ∏ x ∈ S, (D / 4 * #(s x)) ≤ (#(Good S) : ℝ) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Nat.one_le_cast, Nat.one_le_iff_ne_zero, ← pos_iff_ne_zero, card_pos]
      refine ⟨fun _ => a₀, ?_⟩
      simp [Good, Cand]
    | insert x S hxS ih =>
      rw [prod_insert hxS]
      have hSk : #S + 1 ≤ k := by
        have := card_le_univ (insert x S); rwa [card_insert_of_notMem hxS] at this
      have hpowS : D ≤ d ^ #S := pow_le_pow_of_le_one hd.le hd₁ (by omega)
      let Y := (univ \ insert x S).filter (L.Adj x)
      have hYcard : #Y + #S + 1 ≤ k := by
        have h1 : #Y ≤ #(univ \ insert x S) := card_filter_le _ _
        rw [card_sdiff_of_subset (subset_univ _), card_insert_of_notMem hxS, card_univ] at h1
        omega
      let Bad : (β → α) → β → Finset α := fun f y =>
        {v ∈ s x | (#{w ∈ Cand f S y | G.Adj v w} : ℝ) < d * #(Cand f S y)}
      let Ext : (β → α) → Finset α := fun f =>
        (Cand f S x).filter (fun v => v ∉ S.image f ∧ ∀ y ∈ Y, v ∉ Bad f y)
      have hExt : ∀ f ∈ Good S, D / 4 * #(s x) ≤ (#(Ext f) : ℝ) := by
        intro f hf
        obtain ⟨-, -, -, hcand⟩ := mem_filter.1 hf
        have hCand_big : ∀ y ∉ S, D * #(s y) ≤ #(Cand f S y) := fun y hy =>
          (mul_le_mul_of_nonneg_right hpowS (Nat.cast_nonneg _)).trans (hcand y hy)
        have hBad : ∀ y ∈ Y, (#(Bad f y) : ℝ) < η * #(s x) := by
          intro y hy
          simp only [Y, mem_filter, mem_sdiff, mem_univ, true_and, mem_insert, not_or] at hy
          refine CliqueCounting.card_badVertices_lt G hd
            (mul_le_of_le_one_left (Nat.cast_nonneg _) hη₁) fun A hA hA' _ =>
            hs x y hy.2 A hA _ (filter_subset _ _) hA' ?_
          refine le_trans ?_ (hCand_big y hy.1.2)
          gcongr
          nlinarith
        have hsub : Cand f S x ⊆ S.image f ∪ Y.biUnion (Bad f) ∪ Ext f := by
          intro v hv
          by_contra hv'
          simp only [mem_union, not_or, mem_biUnion, not_exists, not_and] at hv'
          exact hv'.2 (mem_filter.2 ⟨hv, hv'.1.1, fun y hy => hv'.1.2 y hy⟩)
        have h1 : (#(Cand f S x) : ℝ) ≤ #S + ∑ y ∈ Y, (#(Bad f y) : ℝ) + #(Ext f) := by
          have := (card_le_card hsub).trans ((card_union_le _ _).trans
            (Nat.add_le_add_right ((card_union_le _ _).trans
              (Nat.add_le_add card_image_le card_biUnion_le)) _))
          exact_mod_cast this
        have h2 : ∑ y ∈ Y, (#(Bad f y) : ℝ) ≤ #Y * (η * #(s x)) := by
          rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun y hy => (hBad y hy).le
        have h3 := hCand_big x hxS
        have h4 := hsize x
        have h5 : ((#Y : ℕ) : ℝ) + #S + 1 ≤ k := by exact_mod_cast hYcard
        set N : ℝ := (#(s x) : ℝ)
        have hN : 0 ≤ N := Nat.cast_nonneg _
        have hY0 : (0 : ℝ) ≤ #Y := Nat.cast_nonneg _
        have hS0 : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
        have e1 : 2 * #Y * (η * N) ≤ D * N := by
          have := mul_le_mul_of_nonneg_right hηd hN
          have : 2 * #Y * (η * N) ≤ 2 * k * η * N := by
            have : 0 ≤ η * N := by positivity
            nlinarith
          linarith
        nlinarith
      have hmem : ∀ f ∈ Good S, ∀ v ∈ Ext f, Function.update f x v ∈ Good (insert x S) := by
        intro f hf v hv
        obtain ⟨hpi, hinj, hadj, hcand⟩ := mem_filter.1 hf
        rw [Fintype.mem_piFinset] at hpi
        obtain ⟨hvC, hvS, hvB⟩ := mem_filter.1 hv
        have hvC' := mem_filter.1 hvC
        have hfS : ∀ z, z ≠ x → Function.update f x v z = f z := fun z hz =>
          Function.update_of_ne hz _ _
        have hfS' : ∀ z ∈ S, Function.update f x v z = f z := fun z hz =>
          hfS z (by rintro rfl; exact hxS hz)
        refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun y => ?_, ?_, ?_, ?_⟩
        · by_cases hyx : y = x
          · subst hyx; simpa using hvC'.1
          · rw [hfS y hyx]
            have := hpi y
            by_cases hyS : y ∈ S
            · simpa [hyS] using this
            · simpa [hyS, hyx] using this
        · rw [coe_insert, Set.injOn_insert (by simpa using hxS)]
          refine ⟨fun a ha b hb h => hinj ha hb ?_, ?_⟩
          · rwa [hfS' a ha, hfS' b hb] at h
          · rintro ⟨z, hz, hzv⟩
            rw [Function.update_self, hfS' z hz] at hzv
            exact hvS (mem_image.2 ⟨z, hz, hzv⟩)
        · have key : ∀ z ∈ S, L.Adj z x → G.Adj (f z) v := fun z hz h => hvC'.2 z hz h
          intro a ha b hb hab
          rcases mem_insert.1 ha with hax | ha' <;> rcases mem_insert.1 hb with hbx | hb'
          · subst hax; subst hbx; exact absurd hab (SimpleGraph.irrefl _)
          · subst hax; rw [Function.update_self, hfS' b hb']; exact (key b hb' hab.symm).symm
          · subst hbx; rw [Function.update_self, hfS' a ha']; exact key a ha' hab
          · rw [hfS' a ha', hfS' b hb']; exact hadj a ha' b hb' hab
        · intro y hy
          rw [mem_insert, not_or] at hy
          rw [card_insert_of_notMem hxS, pow_succ]
          by_cases hxy : L.Adj x y
          · have hyY : y ∈ Y := by simp [Y, hy.1, hy.2, hxy]
            have h1 : ¬ ((#{w ∈ Cand f S y | G.Adj v w} : ℝ) < d * #(Cand f S y)) := fun h =>
              hvB y hyY (mem_filter.2 ⟨hvC'.1, h⟩)
            push Not at h1
            have hsub : {w ∈ Cand f S y | G.Adj v w} ⊆
                Cand (Function.update f x v) (insert x S) y := by
              intro w hw
              simp only [Cand, mem_filter, mem_insert] at hw ⊢
              refine ⟨hw.1.1, ?_⟩
              rintro z (rfl | hz) hzy
              · simpa using hw.2
              · rw [hfS' z hz]; exact hw.1.2 z hz hzy
            calc d ^ #S * d * (#(s y) : ℝ) = d * (d ^ #S * #(s y)) := by ring
              _ ≤ d * #(Cand f S y) := by gcongr; exact hcand y hy.2
              _ ≤ _ := h1
              _ ≤ _ := by exact_mod_cast card_le_card hsub
          · have hsub : Cand f S y ⊆ Cand (Function.update f x v) (insert x S) y := by
              intro w hw
              simp only [Cand, mem_filter, mem_insert] at hw ⊢
              refine ⟨hw.1, ?_⟩
              rintro z (rfl | hz) hzy
              · exact absurd hzy hxy
              · rw [hfS' z hz]; exact hw.2 z hz hzy
            calc d ^ #S * d * (#(s y) : ℝ) ≤ d ^ #S * 1 * #(s y) := by gcongr
              _ = d ^ #S * #(s y) := by ring
              _ ≤ _ := hcand y hy.2
              _ ≤ _ := by exact_mod_cast card_le_card hsub
      have hinj : #((Good S).sigma Ext) ≤ #(Good (insert x S)) := by
        refine card_le_card_of_injOn (fun p => Function.update p.1 x p.2) ?_ ?_
        · rintro ⟨f, v⟩ hp
          simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hp
          exact hmem f hp.1 v hp.2
        · rintro ⟨f, v⟩ hp ⟨f', v'⟩ hp' h
          simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hp hp'
          have hv : v = v' := by simpa using congrFun h x
          subst hv
          have hfx : ∀ g ∈ Good S, g x = a₀ := by
            intro g hg
            have := Fintype.mem_piFinset.1 (mem_filter.1 hg).1 x
            simpa [hxS] using this
          have : f = f' := by
            funext z
            by_cases hzx : z = x
            · subst hzx; rw [hfx f hp.1, hfx f' hp'.1]
            · have := congrFun h z
              simpa [Function.update_of_ne hzx] using this
          subst this; rfl
      rw [Finset.card_sigma] at hinj
      have hsum : ∑ f ∈ Good S, D / 4 * (#(s x) : ℝ) ≤ ∑ f ∈ Good S, (#(Ext f) : ℝ) :=
        sum_le_sum hExt
      rw [sum_const, nsmul_eq_mul] at hsum
      have hfin := (Nat.cast_le (α := ℝ)).2 hinj
      rw [Nat.cast_sum] at hfin
      have hc : (0 : ℝ) ≤ D / 4 * #(s x) := by positivity
      calc D / 4 * #(s x) * ∏ x ∈ S, (D / 4 * #(s x))
          ≤ D / 4 * #(s x) * #(Good S) := mul_le_mul_of_nonneg_left ih hc
        _ = #(Good S) * (D / 4 * #(s x)) := by ring
        _ ≤ _ := hsum.trans hfin
  have hfinal := key univ
  rw [prod_mul_distrib, prod_const, card_univ] at hfinal
  refine hfinal.trans ?_
  have hgood : ∀ f ∈ Good univ, Function.Injective f ∧ (∀ x, f x ∈ s x) ∧
      ∀ x y, L.Adj x y → G.Adj (f x) (f y) := by
    intro f hf
    obtain ⟨hpi, hinj, hadj, -⟩ := mem_filter.1 hf
    refine ⟨fun a b h => hinj (mem_coe.2 (mem_univ a)) (mem_coe.2 (mem_univ b)) h,
      fun x => by simpa using Fintype.mem_piFinset.1 hpi x,
      fun x y h => hadj x (mem_univ x) y (mem_univ y) h⟩
  have hle : Nat.card ↥(Good univ) ≤
      Nat.card {f : β ↪ α // (∀ x, f x ∈ s x) ∧ ∀ x y, L.Adj x y → G.Adj (f x) (f y)} := by
    refine Nat.card_le_card_of_injective
      (fun p => ⟨⟨p.1, (hgood p.1 p.2).1⟩, (hgood p.1 p.2).2⟩) ?_
    intro p q h
    have := congrArg (fun r => (r.1 : β → α)) h
    exact Subtype.ext this
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  exact_mod_cast hle
end GraphRemoval
