-- Prove2me | solution 1 for OnlineBinCover.eq_5
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T07:01:18.720391+00:00
-- url     : https://prove2.me/submissions/bce3088e-fb38-4a80-97a9-e86fd471e481

import Mathlib
import Definitions.hex_ad.hex_35.Def_OnlineBinCover_Basic

set_option autoImplicit false

namespace OBC5
open OnlineBinCover Finset

variable {n : ℕ} (s : Fin n → ℝ)

lemma vol_eq (J : Finset (Fin n)) (b : Fin n → Fin n) :
    volOn s J = ∑ c ∈ J.image b, binLoadOn s J b c := by
  unfold volOn binLoadOn
  exact (Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem b hx) _).symm

lemma load_nn (hs : ValidSizes s) (J : Finset (Fin n)) (b : Fin n → Fin n) (c : Fin n) :
    0 ≤ binLoadOn s J b c :=
  Finset.sum_nonneg (fun t _ => (hs t).1.le)

lemma covered_le (hs : ValidSizes s) (J : Finset (Fin n)) (b : Fin n → Fin n) :
    (coveredOn s J b : ℝ) ≤ volOn s J := by
  rw [vol_eq, coveredOn, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  calc ∑ c ∈ (J.image b).filter (fun ℓ => 1 ≤ binLoadOn s J b ℓ), (1 : ℝ)
      ≤ ∑ c ∈ (J.image b).filter (fun ℓ => 1 ≤ binLoadOn s J b ℓ), binLoadOn s J b c :=
        Finset.sum_le_sum (fun c hc => (Finset.mem_filter.1 hc).2)
    _ ≤ ∑ c ∈ J.image b, binLoadOn s J b c :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun c _ _ => load_nn s hs J b c)

/-- Next-fit invariant: every used bin other than the open one has load in `[1, 2)`, and the open
bin (if any) has load `< 1`. -/
def Inv (J : Finset (Fin n)) (b : Fin n → Fin n) (ℓ : Option (Fin n)) : Prop :=
  (∀ c ∈ J.image b, ℓ ≠ some c → 1 ≤ binLoadOn s J b c ∧ binLoadOn s J b c < 2) ∧
    ∀ l, ℓ = some l → binLoadOn s J b l < 1

lemma load_insert (J : Finset (Fin n)) (i : Fin n) (hi : i ∉ J) (b : Fin n → Fin n) (l c : Fin n) :
    binLoadOn s (insert i J) (Function.update b i l) c =
      binLoadOn s J b c + if l = c then s i else 0 := by
  unfold binLoadOn
  have hJ : J.filter (fun t => Function.update b i l t = c) = J.filter (fun t => b t = c) := by
    apply Finset.filter_congr
    intro t ht
    have : t ≠ i := fun h => hi (h ▸ ht)
    rw [Function.update_of_ne this]
  rw [Finset.filter_insert, Function.update_self]
  split_ifs with h
  · rw [Finset.sum_insert (by simp [hi]), hJ]; ring
  · rw [hJ]; ring

lemma img_insert (J : Finset (Fin n)) (i : Fin n) (hi : i ∉ J) (b : Fin n → Fin n) (l : Fin n) :
    (insert i J).image (Function.update b i l) = insert l (J.image b) := by
  rw [Finset.image_insert, Function.update_self]
  congr 1
  apply Finset.image_congr
  intro t ht
  have : t ≠ i := fun h => hi (h ▸ (Finset.mem_coe.1 ht))
  simp [Function.update_of_ne this]

lemma greedy (hs : ValidSizes s) (J : Finset (Fin n)) : ∃ b ℓ, Inv s J b ℓ := by
  induction J using Finset.induction_on with
  | empty => exact ⟨id, none, by simp [Inv], by simp⟩
  | insert i J hi ih =>
    obtain ⟨b, ℓ, h1, h2⟩ := ih
    -- the label for the new item and its current load
    obtain ⟨l0, hl0, hfresh⟩ : ∃ l0 : Fin n, binLoadOn s J b l0 < 1 ∧
        (∀ l, ℓ = some l → l = l0) := by
      cases ℓ with
      | some l => exact ⟨l, h2 l rfl, fun l' h => (Option.some_injective _ h).symm⟩
      | none =>
        have hlt : (J.image b).card < Fintype.card (Fin n) := by
          calc (J.image b).card ≤ J.card := Finset.card_image_le
            _ < Fintype.card (Fin n) := by
              rw [← Finset.card_univ]
              exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
                ⟨Finset.subset_univ _, fun h => hi (h ▸ Finset.mem_univ i)⟩)
        obtain ⟨f, -, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := J.image b) (t := Finset.univ) (by simpa using hlt)
        refine ⟨f, ?_, fun l h => by simp at h⟩
        have : binLoadOn s J b f = 0 := by
          unfold binLoadOn
          rw [Finset.sum_eq_zero]
          intro t ht
          exact absurd (Finset.mem_image.2 ⟨t, (Finset.mem_filter.1 ht).1,
            (Finset.mem_filter.1 ht).2⟩) hf
        rw [this]; norm_num
    refine ⟨Function.update b i l0,
      if binLoadOn s J b l0 + s i < 1 then some l0 else none, ?_, ?_⟩
    · intro c hc hne
      rw [img_insert J i hi b l0, Finset.mem_insert] at hc
      rw [load_insert s J i hi b l0 c]
      rcases hc with rfl | hc
      · rw [if_pos rfl]
        split_ifs at hne with hlt
        · exact absurd rfl hne
        · push Not at hlt
          exact ⟨hlt, by linarith [(hs i).2]⟩
      · by_cases hcl : l0 = c
        · subst hcl
          rw [if_pos rfl]
          split_ifs at hne with hlt
          · exact absurd rfl hne
          · push Not at hlt
            exact ⟨hlt, by linarith [(hs i).2]⟩
        · rw [if_neg hcl, add_zero]
          refine h1 c hc (fun h => hcl (hfresh c h).symm)
    · intro l hl
      split_ifs at hl with hlt
      · cases hl
        rw [load_insert s J i hi b l0 l0, if_pos rfl]
        exact hlt

end OBC5

open OnlineBinCover in
theorem solution {n : ℕ} (s : Fin n → ℝ) (hs : ValidSizes s) :
    (OPT s : ℝ) ≤ vol s ∧ vol s < 2 * (OPT s : ℝ) + 1 := by
  have hvol : vol s = volOn s Finset.univ := rfl
  refine ⟨?_, ?_⟩
  · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n → Fin n))
      ⟨id, Finset.mem_univ _⟩ (fun a => coveredOn s Finset.univ a)
    unfold OPT OPTon
    rw [ha, hvol]
    exact OBC5.covered_le s hs _ a
  · obtain ⟨b, ℓ, h1, h2⟩ := OBC5.greedy s hs Finset.univ
    have hcov : coveredOn s Finset.univ b ≤ OPT s :=
      Finset.le_sup (f := fun a => coveredOn s Finset.univ a) (Finset.mem_univ b)
    set I := Finset.univ.image b with hI
    set L := fun c => binLoadOn s Finset.univ b c with hL
    have hsplit := Finset.sum_filter_add_sum_filter_not I (fun c => ℓ = some c) L
    have hA : ∑ c ∈ I.filter (fun c => ℓ = some c), L c < 1 := by
      cases ℓ with
      | none => simp
      | some l =>
        calc ∑ c ∈ I.filter (fun c => some l = some c), L c ≤ ∑ c ∈ {l}, L c :=
              Finset.sum_le_sum_of_subset_of_nonneg (by
                intro c hc
                rw [Finset.mem_filter] at hc
                simp [Option.some_injective _ hc.2])
                (fun c _ _ => OBC5.load_nn s hs _ b c)
          _ = L l := Finset.sum_singleton _ _
          _ < 1 := h2 l rfl
    have hB : ∑ c ∈ I.filter (fun c => ¬ ℓ = some c), L c ≤
        2 * ((I.filter (fun c => ¬ ℓ = some c)).card : ℝ) := by
      have := Finset.sum_le_card_nsmul (I.filter (fun c => ¬ ℓ = some c)) L 2 (fun c hc => by
        rw [Finset.mem_filter] at hc
        exact (h1 c hc.1 hc.2).2.le)
      rw [nsmul_eq_mul] at this
      linarith
    have hC : (I.filter (fun c => ¬ ℓ = some c)).card ≤ coveredOn s Finset.univ b := by
      unfold coveredOn
      apply Finset.card_le_card
      intro c hc
      rw [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, (h1 c hc.1 hc.2).1⟩
    have hv : vol s = ∑ c ∈ I, L c := by rw [hvol, OBC5.vol_eq s Finset.univ b]
    have hC' : ((I.filter (fun c => ¬ ℓ = some c)).card : ℝ) ≤ OPT s := by
      exact_mod_cast hC.trans hcov
    rw [hv, ← hsplit]
    linarith

#print axioms solution
