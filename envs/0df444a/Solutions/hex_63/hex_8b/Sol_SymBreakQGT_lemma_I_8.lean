-- Prove2me | solution 1 for SymBreakQGT.lemma_I_8
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:59:08.664905+00:00
-- url     : https://prove2.me/submissions/cd29d508-5f09-4b32-b11f-4347523904d7

import Mathlib
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT
namespace HI
open OneHalfDeFinetti

variable {D : ℕ}

abbrev Cell (lam : Fin D → ℕ) : Type := ↥(cells lam)

lemma cell_lt' (lam : Fin D → ℕ) (c : Cell lam) : c.1.2 < lam c.1.1 := by
  have := c.2
  simp only [cells, Finset.mem_filter] at this
  exact this.2

lemma mem_cells (lam : Fin D → ℕ) (a : Fin D) (j : ℕ) (h : j < lam a) : (a, j) ∈ cells lam := by
  simp only [cells, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
    true_and]
  exact ⟨lt_of_lt_of_le h (Finset.single_le_sum (f := lam) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ a)), h⟩

lemma rank_iff (μ : Fin D → ℝ) (hμ : Antitone μ) (i : Fin D) :
    (i : ℕ) < rankOf μ ↔ 0 < μ i := by
  classical
  unfold rankOf
  constructor
  · intro h
    by_contra hn
    have hsub : (Finset.univ.filter fun j => 0 < μ j) ⊆ Finset.Iio i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_Iio]
      by_contra hji
      exact hn (lt_of_lt_of_le hj (hμ (not_lt.mp hji)))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega
  · intro h
    have hsub : Finset.Iic i ⊆ (Finset.univ.filter fun j => 0 < μ j) := by
      intro j hj
      rw [Finset.mem_Iic] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_lt_of_le h (hμ hj)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega

lemma rowcard (lam : Fin D → ℕ) (a : Fin D) :
    (Finset.univ.filter (fun c : Cell lam => c.1.1 = a)).card = lam a := by
  classical
  rw [← Finset.card_range (lam a)]
  refine Finset.card_bij (fun c _ => c.1.2) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [Finset.mem_range, ← hc]; exact cell_lt' lam c
  · intro c hc c' hc' h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hc'
    exact Subtype.ext (Prod.ext (hc.trans hc'.symm) h)
  · intro j hj
    exact ⟨⟨(a, j), mem_cells lam a j (Finset.mem_range.mp hj)⟩, by simp, rfl⟩

lemma sumLam (lam : Fin D → ℕ) (A : Finset (Fin D)) :
    ∑ a ∈ A, lam a = (Finset.univ.filter (fun c : Cell lam => c.1.1 ∈ A)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun c : Cell lam => c.1.1) (t := A)
    (fun c hc => by simpa using hc)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← rowcard lam a]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact ⟨h ▸ ha, h⟩
  · intro h; exact h.2


lemma card_cells (lam : Fin D → ℕ) : Fintype.card (Cell lam) = ∑ i, lam i := by
  classical
  rw [sumLam lam Finset.univ]
  simp

lemma dimV_pos (lam : Fin D → ℕ) : 0 < dimV lam := by
  classical
  unfold dimV
  rw [Finset.card_pos]
  let key : Cell lam → Fin D ×ₗ ℕ := fun c => toLex c.1
  have keyinj : Function.Injective key := by
    intro a b h
    exact Subtype.ext (toLex.injective h)
  let r : Cell lam → ℕ := fun c => (Finset.univ.filter (fun c' : Cell lam => key c' < key c)).card
  have rmono : ∀ a b : Cell lam, key a < key b → r a < r b := by
    intro a b hab
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, by simp [hab], by simp⟩
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact lt_trans hc hab
  have rlt : ∀ c : Cell lam, r c < ∑ i, lam i := by
    intro c
    rw [← card_cells lam, ← Finset.card_univ]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
    exact ⟨c, Finset.mem_univ _, by simp⟩
  let T : Cell lam → Fin (∑ i, lam i) := fun c => ⟨r c, rlt c⟩
  have Tinj : Function.Injective T := by
    intro a b h
    by_contra hne
    have hr : r a = r b := congrArg Fin.val h
    rcases lt_trichotomy (key a) (key b) with h1 | h1 | h1
    · exact absurd hr (rmono a b h1).ne
    · exact hne (keyinj h1)
    · exact absurd hr (rmono b a h1).ne'
  refine ⟨T, ?_⟩
  unfold syt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨Tinj, by rw [card_cells, Fintype.card_fin]⟩
  · intro a b h1 h2
    apply rmono
    show toLex a.1 < toLex b.1
    rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨h1, h2⟩
  · intro a b h1 h2
    apply rmono
    show toLex a.1 < toLex b.1
    rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inl h2

lemma schur_nonneg (μ : Fin D → ℝ) (hμ0 : ∀ i, 0 ≤ μ i) (lam : Fin D → ℕ) :
    0 ≤ schur D lam μ := by
  unfold schur
  exact Finset.sum_nonneg fun T _ => Finset.prod_nonneg fun a _ => hμ0 _

end HI
end SymBreakQGT

open SymBreakQGT SymBreakQGT.HI OneHalfDeFinetti

theorem solution {D : ℕ} (μ : Fin D → ℝ) (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) (n : ℕ) (lam : Fin D → ℕ) (hlam : lam ∈ OneHalfDeFinetti.Par n D) :
    0 < pLam μ lam ↔ RowsBeyondRankVanish μ lam := by
  classical
  have hpar : ∀ a b : Fin D, a ≤ b → lam b ≤ lam a := by
    have h' : lam ∈ (Fintype.piFinset fun _ : Fin D => Finset.range (n + 1)).filter
        (fun la => (∀ i j : Fin D, i ≤ j → la j ≤ la i) ∧ ∑ i, la i = n) := hlam
    exact (Finset.mem_filter.mp h').2.1
  have hdim : (0:ℝ) < dimV lam := by exact_mod_cast dimV_pos lam
  unfold pLam
  constructor
  · intro hp
    have hs : schur D lam μ ≠ 0 := by
      intro h; rw [h, mul_zero] at hp; exact lt_irrefl _ hp
    unfold schur at hs
    obtain ⟨T, hT, hTne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    have hTpos : ∀ a : Cell lam, ((T a : Fin D) : ℕ) < rankOf μ := by
      intro a
      rw [rank_iff μ hμ]
      have := Finset.prod_ne_zero_iff.mp hTne a (Finset.mem_univ _)
      exact lt_of_le_of_ne (hμ0 _) (Ne.symm this)
    unfold ssyt at hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    intro i hi
    by_contra hne
    have hpos : 0 < lam i := Nat.pos_of_ne_zero hne
    have hc : ∀ a : Fin D, a ≤ i → (a, 0) ∈ cells lam := fun a ha =>
      mem_cells lam a 0 (lt_of_lt_of_le hpos (hpar a i ha))
    have hind : ∀ m : ℕ, ∀ (h : m < D) (hm : (⟨m, h⟩ : Fin D) ≤ i),
        m ≤ ((T ⟨(⟨m, h⟩, 0), hc _ hm⟩ : Fin D) : ℕ) := by
      intro m
      induction m with
      | zero => intro h hm; exact Nat.zero_le _
      | succ m ih =>
        intro h hm
        have h' : m < D := by omega
        have hm' : (⟨m, h'⟩ : Fin D) ≤ i := le_trans (by simp [Fin.le_def]) hm
        have h1 := ih h' hm'
        have h2 := hT.2 ⟨(⟨m, h'⟩, 0), hc _ hm'⟩ ⟨(⟨m + 1, h⟩, 0), hc _ hm⟩ rfl
          (by simp [Fin.lt_def])
        have h3 : ((T ⟨(⟨m, h'⟩, 0), hc _ hm'⟩ : Fin D) : ℕ) <
            ((T ⟨(⟨m + 1, h⟩, 0), hc _ hm⟩ : Fin D) : ℕ) := h2
        omega
    have h4 := hind i.1 i.2 (le_refl _)
    have h5 := hTpos ⟨(⟨i.1, i.2⟩, 0), hc _ (le_refl _)⟩
    omega
  · intro hrow
    apply mul_pos hdim
    unfold schur
    let T0 : Cell lam → Fin D := fun c => c.1.1
    have hT0 : T0 ∈ ssyt D lam := by
      unfold ssyt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun a b h _ => le_of_eq h, fun a b _ h => h⟩
    have hterm : 0 < ∏ a : Cell lam, μ (T0 a) := by
      apply Finset.prod_pos
      intro c _
      rw [← rank_iff μ hμ]
      by_contra hge
      have := hrow c.1.1 (not_lt.mp hge)
      have h2 := cell_lt' lam c
      omega
    calc 0 < ∏ a : Cell lam, μ (T0 a) := hterm
      _ ≤ _ := Finset.single_le_sum (f := fun T : Cell lam → Fin D => ∏ a : Cell lam, μ (T a))
          (fun T _ => Finset.prod_nonneg fun a _ => hμ0 _) hT0
