-- Prove2me | solution 1 for ReplParity.lemma_3_2_truncation
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T06:30:38.970364+00:00
-- url     : https://prove2.me/submissions/b9c7bfc0-703d-4af4-bc8b-c7c69732c06b

import Mathlib
import Definitions.hex_90.hex_ab.Def_ReplParity_tokens

namespace RPAux
open ReplParity

section
variable {τ τ' : Type} [LinearOrder τ'] (key : τ → τ')

def rk (T : Finset τ) (t : τ) : ℕ := (T.filter (fun t' => key t' < key t)).card

lemma firstK_mem (κ : ℕ) (T : Finset τ) (t : τ) :
    t ∈ firstK key κ T ↔ t ∈ T ∧ rk key T t < κ := by
  unfold firstK rk
  exact Finset.mem_filter

lemma firstK_down (κ : ℕ) (T : Finset τ) (x y : τ) (hx : x ∈ firstK key κ T) (hy : y ∈ T)
    (hle : key y ≤ key x) : y ∈ firstK key κ T := by
  rw [firstK_mem] at hx ⊢
  refine ⟨hy, lt_of_le_of_lt (Finset.card_le_card ?_) hx.2⟩
  intro t ht
  rw [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, lt_of_lt_of_le ht.2 hle⟩

lemma firstK_card [DecidableEq τ] (κ : ℕ) (T : Finset τ) (hinj : Set.InjOn key (T : Set τ))
    (hκ : κ ≤ T.card) : (firstK key κ T).card = κ := by
  have hrlt : ∀ t ∈ T, rk key T t < T.card := by
    intro t ht
    unfold rk
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨t, ht, by simp⟩
  have hrmono : ∀ a ∈ T, ∀ b ∈ T, key a < key b → rk key T a < rk key T b := by
    intro a ha b hb hab
    unfold rk
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩, by simp⟩
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨ht.1, lt_trans ht.2 hab⟩
  have hrinj : Set.InjOn (rk key T) (T : Set τ) := by
    intro a ha b hb hab
    by_contra hne
    have hk : key a ≠ key b := fun h => hne (hinj ha hb h)
    rcases lt_or_gt_of_ne hk with h | h
    · exact absurd hab (hrmono a ha b hb h).ne
    · exact absurd hab (hrmono b hb a ha h).ne'
  have himg : T.image (rk key T) = Finset.range T.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (hrlt t ht)
    · rw [Finset.card_image_of_injOn hrinj, Finset.card_range]
  have hF : firstK key κ T = T.filter (fun t => rk key T t < κ) := rfl
  have e : (T.filter (fun t => rk key T t < κ)).image (rk key T) = Finset.range κ := by
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨t, ⟨_, h⟩, rfl⟩
      exact h
    · intro hi
      have hmem : i ∈ T.image (rk key T) := by
        rw [himg]
        exact Finset.mem_range.mpr (by omega)
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hmem
      exact ⟨t, ⟨ht, hi⟩, rfl⟩
  have hinj' : Set.InjOn (rk key T) ((T.filter (fun t => rk key T t < κ) : Finset τ) : Set τ) :=
    Set.InjOn.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) hrinj
  rw [hF, ← Finset.card_image_of_injOn hinj', e, Finset.card_range]

lemma partA [DecidableEq τ] (T T' : Finset τ) (K κ : ℕ)
    (hinj : Set.InjOn key (↑(T ∪ T') : Set τ)) (hT : T.card = K) (hT' : T'.card = K)
    (hκ : κ ≤ K) :
    (symmDiff (firstK key κ T) (firstK key κ T')).card =
        2 * max (firstK key κ T \ T').card (firstK key κ T' \ T).card ∧
      2 * max (firstK key κ T \ T').card (firstK key κ T' \ T).card ≤ (symmDiff T T').card := by
  have hAT : firstK key κ T ⊆ T := Finset.filter_subset _ _
  have hBT : firstK key κ T' ⊆ T' := Finset.filter_subset _ _
  have hcA : (firstK key κ T).card = κ :=
    firstK_card key κ T (Set.InjOn.mono (Finset.coe_subset.mpr Finset.subset_union_left) hinj)
      (by omega)
  have hcB : (firstK key κ T').card = κ :=
    firstK_card key κ T' (Set.InjOn.mono (Finset.coe_subset.mpr Finset.subset_union_right) hinj)
      (by omega)
  have hsd : ∀ X Y : Finset τ, (symmDiff X Y).card = (X \ Y).card + (Y \ X).card := by
    intro X Y
    rw [symmDiff_def, Finset.sup_eq_union]
    exact Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  have hcomm : (firstK key κ T \ firstK key κ T').card = (firstK key κ T' \ firstK key κ T).card :=
    Finset.card_sdiff_comm (hcA.trans hcB.symm)
  have hTT : (T \ T').card = (T' \ T).card := Finset.card_sdiff_comm (hT.trans hT'.symm)
  have h1 : (firstK key κ T \ T').card ≤ (firstK key κ T \ firstK key κ T').card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hBT)
  have h2 : (firstK key κ T' \ T).card ≤ (firstK key κ T' \ firstK key κ T).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hAT)
  have h3 : (firstK key κ T \ T').card ≤ (T \ T').card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff hAT (Finset.Subset.refl _))
  have h4 : (firstK key κ T' \ T).card ≤ (T' \ T).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff hBT (Finset.Subset.refl _))
  have hmain : (firstK key κ T \ firstK key κ T').card = (firstK key κ T \ T').card ∨
      (firstK key κ T' \ firstK key κ T).card = (firstK key κ T' \ T).card := by
    by_cases hsub : firstK key κ T ∩ T' ⊆ firstK key κ T'
    · left
      congr 1
      ext x
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨hxA, hxB⟩
        exact ⟨hxA, fun hxT' => hxB (hsub (Finset.mem_inter.mpr ⟨hxA, hxT'⟩))⟩
      · rintro ⟨hxA, hxT'⟩
        exact ⟨hxA, fun hxB => hxT' (hBT hxB)⟩
    · right
      obtain ⟨x, hx, hxB⟩ := Finset.not_subset.mp hsub
      obtain ⟨hxA, hxT'⟩ := Finset.mem_inter.mp hx
      have hsub' : firstK key κ T' ∩ T ⊆ firstK key κ T := by
        intro y hy
        obtain ⟨hyB, hyT⟩ := Finset.mem_inter.mp hy
        by_contra hyA
        rcases le_total (key x) (key y) with hle | hle
        · exact hxB (firstK_down key κ T' y x hyB hxT' hle)
        · exact hyA (firstK_down key κ T x y hxA hyT hle)
      congr 1
      ext y
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨hyB, hyA⟩
        exact ⟨hyB, fun hyT => hyA (hsub' (Finset.mem_inter.mpr ⟨hyB, hyT⟩))⟩
      · rintro ⟨hyB, hyT⟩
        exact ⟨hyB, fun hyA => hyT (hAT hyA)⟩
  rw [hsd, hsd]
  constructor
  · rcases hmain with h | h <;> omega
  · omega

end

lemma mem_tokens {n : ℕ} (S : List (Vec n)) (V : Subsp n) (j : ℕ) :
    (V, j) ∈ tokens S ↔ 1 ≤ j ∧ j ≤ tokWeight S V := by
  unfold tokens
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Icc,
    Prod.mk.injEq]
  constructor
  · rintro ⟨W, i, hi, rfl, rfl⟩
    exact hi
  · intro h
    exact ⟨V, j, h, rfl, rfl⟩

open Classical in
lemma card_symmDiff_tokens {n : ℕ} (S S' : List (Vec n)) :
    ((symmDiff (tokens S) (tokens S')).card : ℤ) =
      ∑ V : Subsp n, (Module.finrank (ZMod 2) V : ℤ) * |(mult S V : ℤ) - mult S' V| := by
  have hfib : ∀ (V : Subsp n) (F : Finset (Subsp n × ℕ)),
      (∀ p, p ∈ F ↔ p ∈ symmDiff (tokens S) (tokens S') ∧ p.1 = V) →
      F.card = max (tokWeight S V) (tokWeight S' V) - min (tokWeight S V) (tokWeight S' V) := by
    intro V F hF
    have e : F = (Finset.Ioc (min (tokWeight S V) (tokWeight S' V))
        (max (tokWeight S V) (tokWeight S' V))).image (fun j => (V, j)) := by
      ext p
      obtain ⟨W, j⟩ := p
      rw [hF]
      simp only [Finset.mem_symmDiff, mem_tokens, Finset.mem_image, Finset.mem_Ioc, Prod.mk.injEq]
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨j, by omega, rfl, rfl⟩
      · rintro ⟨i, hi, rfl, rfl⟩
        exact ⟨by omega, rfl⟩
    rw [e, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Nat.card_Ioc]
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  push_cast
  apply Finset.sum_congr rfl
  intro V _
  refine (congrArg (Nat.cast : ℕ → ℤ) (hfib V _ ?_)).trans ?_
  · intro p
    rw [Finset.mem_filter]
  · unfold tokWeight
    rcases le_total (mult S V) (mult S' V) with h | h
    · have h' : Module.finrank (ZMod 2) V * mult S V ≤ Module.finrank (ZMod 2) V * mult S' V :=
        Nat.mul_le_mul_left _ h
      have hz : (mult S V : ℤ) ≤ mult S' V := by exact_mod_cast h
      rw [max_eq_right h', min_eq_left h', Nat.cast_sub h', abs_of_nonpos (by linarith)]
      push_cast
      ring
    · have h' : Module.finrank (ZMod 2) V * mult S' V ≤ Module.finrank (ZMod 2) V * mult S V :=
        Nat.mul_le_mul_left _ h
      have hz : (mult S' V : ℤ) ≤ mult S V := by exact_mod_cast h
      rw [max_eq_left h', min_eq_right h', Nat.cast_sub h', abs_of_nonneg (by linarith)]
      push_cast
      ring

open Classical in
lemma sum_finrank_le {n : ℕ} (S S' : List (Vec n)) :
    ∑ V : Subsp n, (Module.finrank (ZMod 2) V : ℤ) * |(mult S V : ℤ) - mult S' V| ≤
      n * ∑ V : Subsp n, |(mult S V : ℤ) - mult S' V| := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro V _
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h := Submodule.finrank_le V
  have h2 : Module.finrank (ZMod 2) V ≤ n := by
    first
      | (rw [Module.finrank_fin_fun] at h; exact h)
      | simpa using h
  exact_mod_cast h2

end RPAux

open ReplParity

open Classical in
theorem solution :
    (∀ {τ τ' : Type} [DecidableEq τ] [LinearOrder τ'] (key : τ → τ') (T T' : Finset τ) (K κ : ℕ),
      Set.InjOn key (↑(T ∪ T') : Set τ) → T.card = K → T'.card = K → κ ≤ K →
      (symmDiff (firstK key κ T) (firstK key κ T')).card =
          2 * max (firstK key κ T \ T').card (firstK key κ T' \ T).card ∧
        2 * max (firstK key κ T \ T').card (firstK key κ T' \ T).card ≤ (symmDiff T T').card) ∧
    (∀ (n : ℕ) (S S' : List (Vec n)),
      ((symmDiff (tokens S) (tokens S')).card : ℤ) =
          ∑ V : Subsp n, (Module.finrank (ZMod 2) V : ℤ) * |(mult S V : ℤ) - mult S' V| ∧
        ∑ V : Subsp n, (Module.finrank (ZMod 2) V : ℤ) * |(mult S V : ℤ) - mult S' V| ≤
          n * ∑ V : Subsp n, |(mult S V : ℤ) - mult S' V|) := by
  refine ⟨?_, ?_⟩
  · intro τ τ' _ _ key T T' K κ hinj hT hT' hκ
    exact RPAux.partA key T T' K κ hinj hT hT' hκ
  · intro n S S'
    exact ⟨RPAux.card_symmDiff_tokens S S', RPAux.sum_finrank_le S S'⟩
