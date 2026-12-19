-- Prove2me | solution 1 for MultidimBFM.lemma_4_11
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:59:12.911083+00:00
-- url     : https://prove2.me/submissions/d69414f0-ac6a-45ef-98ad-23c35ab8ace0

import Mathlib
import Definitions.hex_06.hex_5e.Def_MultidimBFM_RandomPartition
open MultidimBFM

open Finset

private def flipSide {k : ℕ} (I : Finset (Fin k)) (w : Split k) : Split k :=
  fun i => if i ∈ I then !(w i) else w i

private theorem flipSide_twice {k : ℕ} (I : Finset (Fin k)) (w : Split k) :
    flipSide I (flipSide I w) = w := by
  funext i
  by_cases hi : i ∈ I <;> simp [flipSide, hi]

private theorem pack {k : ℕ} (A : Finset (Split k))
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      ∀ I : Finset (Fin k), I.card ≤ 1 →
      (∀ i, i ∉ I → a i = true ∨ b i = true ∨ c i = true ∨ d i = true) → False) :
    4 * A.card ≤ 2 ^ k := by
  classical
  let Cover (I : Finset (Fin k)) := ∃ a ∈ A, ∃ b ∈ A,
    ∀ i ∈ I, a i = true ∨ b i = true
  by_cases he : A.Nonempty
  · have hn : ¬ Cover univ := by
      rintro ⟨a, ha, b, hb, hab⟩
      exact h a ha b hb a ha b hb ∅ (by simp) fun i _ =>
        (hab i (mem_univ _)).imp_right Or.inl
    let D := univ.filter fun I => ¬ Cover I
    obtain ⟨I, hi, hm⟩ := exists_min_image D card ⟨univ, mem_filter.mpr ⟨mem_univ _, hn⟩⟩
    have hi' := (mem_filter.mp hi).2
    obtain ⟨i, hit⟩ : I.Nonempty := by
      by_contra! hem
      obtain ⟨a, ha⟩ := he
      exact hi' ⟨a, ha, a, ha, by simp [hem]⟩
    have her : Cover (I.erase i) := by
      by_contra hc
      exact (card_erase_lt_of_mem hit).not_ge (hm _ (mem_filter.mpr ⟨mem_univ _, hc⟩))
    obtain ⟨a, ha, b, hb, hab⟩ := her
    have hco : ¬ Cover (univ \ I) := by
      rintro ⟨c, hc, d, hd, hcd⟩
      apply h a ha b hb c hc d hd {i} (by simp)
      intro j hj
      by_cases hjI : j ∈ I
      · exact (hab j (mem_erase.mpr ⟨by simpa using hj, hjI⟩)).imp_right Or.inl
      · exact Or.inr (Or.inr (hcd j (mem_sdiff.mpr ⟨mem_univ _, hjI⟩)))
    let E := A ∪ A.image (flipSide I)
    have hdis : Disjoint A (A.image (flipSide I)) := by
      apply disjoint_left.mpr
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
      exact hi' ⟨flipSide I y, hx, y, hy, by intro j hj; simp [flipSide, hj]⟩
    have hin (x : Split k) (hx : x ∈ E) : ∃ y ∈ A, ∀ j ∉ I, x j = y j := by
      rcases mem_union.mp hx with h1 | h2
      · exact ⟨x, h1, fun _ _ => rfl⟩
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp h2
        exact ⟨y, hy, by intro j hj; simp [flipSide, hj]⟩
    have hdis' : Disjoint E (E.image (flipSide univ)) := by
      apply disjoint_left.mpr
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
      obtain ⟨z, hz, hz'⟩ := hin _ hx
      obtain ⟨t, ht, ht'⟩ := hin _ hy
      apply hco
      refine ⟨z, hz, t, ht, ?_⟩
      intro j hj
      have hj' := (mem_sdiff.mp hj).2
      rw [← hz' j hj', ← ht' j hj']
      simp [flipSide]
    have hcount := card_le_univ (E ∪ E.image (flipSide univ))
    have hcard (F : Finset (Split k)) (J : Finset (Fin k)) : (F.image (flipSide J)).card = F.card :=
      card_image_of_injective _ (Function.LeftInverse.injective (flipSide_twice J))
    rw [card_union_of_disjoint hdis', hcard, show E.card = A.card + A.card from
      (card_union_of_disjoint hdis).trans (by rw [hcard])] at hcount
    simpa [Split, Fintype.card_fun, show 4 * A.card = A.card + A.card + (A.card + A.card) by omega] using hcount
  · simp [not_nonempty_iff_eq_empty.mp he]

private theorem countGood {k : ℕ} (P : Split k → Prop) [DecidablePred P]
    (h : 4 * (univ.filter (fun w => ¬ P w)).card ≤ 2 ^ k) :
    1 / 2 ≤ splitProb (fun w => P w ∧ P (flipSide univ w)) := by
  classical
  let A := univ.filter (fun w => ¬ P w)
  let D := univ.filter (fun w => P w ∧ P (flipSide univ w))
  have hs : (univ : Finset (Split k)) ⊆ D ∪ (A ∪ A.image (flipSide univ)) := by
    intro w _
    by_cases hp : P w
    · by_cases hq : P (flipSide univ w)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hp, hq⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
          ⟨flipSide univ w, mem_filter.mpr ⟨mem_univ _, hq⟩, flipSide_twice _ _⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hp⟩))
  have hn := (card_le_card hs).trans (card_union_le _ _)
  have hu := card_union_le A (A.image (flipSide univ))
  have he : (A.image (flipSide univ)).card ≤ A.card := card_image_le
  have htot : (univ : Finset (Split k)).card = 2 ^ k := by simp [Split, Fintype.card_fun]
  rw [htot] at hn
  change 4 * A.card ≤ _ at h
  have ht : 2 ^ k ≤ 2 * D.card := by omega
  unfold splitProb
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).mpr
  have h' : (2 : ℝ) ^ k ≤ 2 * (D.card : ℝ) := by exact_mod_cast ht
  rw [filter_congr_decidable univ (fun w => P w ∧ P (flipSide univ w)) _]
  change 1 / 2 * (2 : ℝ) ^ k ≤ D.card
  linarith

theorem solution {n k : ℕ} (owner : Fin n → Fin k) (g : Finset (Fin n) → ℝ)
    (hg0 : g ∅ = 0) (hgnn : ∀ S, 0 ≤ g S) (hsub : IsSubadditive g) (ℓ : ℕ)
    (S : Finset (Fin n)) :
    1 / 2 ≤ splitProb (fun ω =>
      vMinus owner g (4 * ℓ + 1) S / 4 ≤ vMinus owner g ℓ (S ∩ U1 owner ω) ∧
        vMinus owner g (4 * ℓ + 1) S / 4 ≤ vMinus owner g ℓ (S ∩ U2 owner ω)) := by
  classical
  let z := vMinus owner g (4 * ℓ + 1) S / 4
  let P := fun w : Split k => z ≤ vMinus owner g ℓ (S ∩ U2 owner w)
  have hu (w : Split k) : U2 owner (flipSide univ w) = U1 owner w := by
    ext e
    simp [U2, U1, flipSide]
  suffices h : 1 / 2 ≤ splitProb (fun w => P w ∧ P (flipSide univ w)) by
    simpa only [P, hu, z, and_comm] using h
  apply countGood
  apply pack
  let cut := fun (w : Split k) (J : Finset (Fin k)) => (S ∩ U2 owner w) \ J.biUnion (G owner)
  have witness (w : Split k) (hw : w ∈ univ.filter fun w => ¬ P w) :
      ∃ J : Finset (Fin k), J.card ≤ ℓ ∧ g (cut w J) < z := by
    have h := lt_of_not_ge (mem_filter.mp hw).2
    let F := univ.filter fun J : Finset (Fin k) => J.card ≤ ℓ
    have hne : F.Nonempty := ⟨∅, by simp [F]⟩
    obtain ⟨J, hJ, he⟩ := exists_mem_eq_inf' hne (fun J => g (cut w J))
    change fmin F (fun J => g (cut w J)) < z at h
    rw [fmin, dif_pos hne, he] at h
    exact ⟨J, (mem_filter.mp hJ).2, h⟩
  intro a ha b hb c hc d hd I hi hcover
  obtain ⟨A, hA, ha'⟩ := witness a ha
  obtain ⟨B, hB, hb'⟩ := witness b hb
  obtain ⟨C, hC, hc'⟩ := witness c hc
  obtain ⟨D, hD, hd'⟩ := witness d hd
  let J := univ.filter fun i => ¬ ((a i = true ∧ i ∉ A) ∨ (b i = true ∧ i ∉ B) ∨
    (c i = true ∧ i ∉ C) ∨ (d i = true ∧ i ∉ D))
  have hJ : J.card ≤ 4 * ℓ + 1 := by
    have hsubJ : J ⊆ I ∪ (A ∪ B) ∪ (C ∪ D) := by
      intro j hj
      have hj' := (mem_filter.mp hj).2
      by_contra hn
      simp only [mem_union, not_or] at hn
      rcases hcover j hn.1.1 with h | h | h | h
      · exact hj' (.inl ⟨h, hn.1.2.1⟩)
      · exact hj' (.inr (.inl ⟨h, hn.1.2.2⟩))
      · exact hj' (.inr (.inr (.inl ⟨h, hn.2.1⟩)))
      · exact hj' (.inr (.inr (.inr ⟨h, hn.2.2⟩)))
    have hu1 := card_union_le A B
    have hu2 := card_union_le C D
    have hu3 := card_union_le I (A ∪ B)
    have hu4 := (card_le_card hsubJ).trans (card_union_le _ _)
    omega
  have he : S \ J.biUnion (G owner) = (cut a A ∪ cut b B) ∪ (cut c C ∪ cut d D) := by
    ext e
    simp [cut, U2, G, J]
    tauto
  have hbnd : vMinus owner g (4 * ℓ + 1) S ≤ g (S \ J.biUnion (G owner)) := by
    let F := univ.filter fun K : Finset (Fin k) => K.card ≤ 4 * ℓ + 1
    have hm : J ∈ F := mem_filter.mpr ⟨mem_univ _, hJ⟩
    rw [vMinus, fmin, dif_pos (show F.Nonempty from ⟨_, hm⟩)]
    exact inf'_le _ hm
  rw [he] at hbnd
  have hsum := hbnd.trans ((hsub _ _).trans (add_le_add (hsub _ _) (hsub _ _)))
  dsimp [z] at ha' hb' hc' hd'
  linarith only [hsum, ha', hb', hc', hd']
