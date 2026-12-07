-- Prove2me | solution 1 for DDNNFNeg.lemma_5_5_claim
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:51:04.782297+00:00
-- url     : https://prove2.me/submissions/039819fd-27cb-4043-abce-e9ce5c43c103

import Mathlib
import Definitions.hex_14.hex_ef.Def_DDNNFNeg_fG
import Definitions.hex_c3.hex_8a.Def_DDNNFNeg_IsProperEdgeColoring
import Definitions.hex_e7.hex_d6.Def_DDNNFNeg_IsRectangle
import Definitions.hex_48.hex_a2.Def_DDNNFNeg_IsFree
import Definitions.hex_73.hex_72.Def_DDNNFNeg_indepSets

namespace CCDD
open DDNNFNeg

theorem mix_mem {n : ℕ} (A : Finset (Fin n)) (R : Set (Fin n → Bool)) (hR : IsRectangle A R)
    (x1 x2 : Fin n → Bool) (h1 : x1 ∈ R) (h2 : x2 ∈ R) :
    (fun a => if a ∈ A then x1 a else x2 a) ∈ R := by
  obtain ⟨S, T, rfl⟩ := hR
  refine ⟨?_, ?_⟩
  · have : (fun a : A => if (a : Fin n) ∈ A then x1 a else x2 a) = fun a : A => x1 a := by
      funext a; rw [if_pos a.2]
    rw [this]; exact h1.1
  · have : (fun b : ↥(Aᶜ) => if (b : Fin n) ∈ A then x1 b else x2 b) = fun b : ↥(Aᶜ) => x2 b := by
      funext b; rw [if_neg (Finset.mem_compl.1 b.2)]
    rw [this]; exact h2.2

theorem indep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → Bool)
    (hx : x ∈ indepSets G) (a b : Fin n) (hab : G.Adj a b) (ha : x a = true) (hb : x b = true) :
    False := by
  unfold indepSets at hx
  exact (Finset.mem_filter.1 hx).2 a b hab ⟨ha, hb⟩

/-- every edge of the mixed assignment is one of the chosen edges -/
theorem cross {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (u v : Fin k → Fin n) (huA : ∀ i, u i ∈ A) (hvA : ∀ i, v i ∉ A)
    (hdisj : ∀ i j, i ≠ j → Disjoint (edgeNbhd G s(u i, v i)) (edgeNbhd G s(u j, v j)))
    (z x1 x2 : Fin n → Bool) (hx1 : x1 ∈ indepSets G) (hx2 : x2 ∈ indepSets G)
    (hz1 : ∀ t, (∀ j, t ≠ u j ∧ t ≠ v j) → x1 t = z t)
    (hz2 : ∀ t, (∀ j, t ≠ u j ∧ t ≠ v j) → x2 t = z t)
    (a b : Fin n) (hab : G.Adj a b) (haA : a ∈ A) (hbA : b ∉ A)
    (ha : x1 a = true) (hb : x2 b = true) : ∃ j, a = u j ∧ b = v j := by
  have h1 : ∃ j, a = u j := by
    by_contra hc
    push_neg at hc
    have hz : ∀ j, a ≠ u j ∧ a ≠ v j := fun j => ⟨hc j, fun h => hvA j (h ▸ haA)⟩
    have : x2 a = true := by rw [hz2 a hz, ← hz1 a hz]; exact ha
    exact indep G x2 hx2 a b hab this hb
  have h2 : ∃ l, b = v l := by
    by_contra hc
    push_neg at hc
    have hz : ∀ j, b ≠ u j ∧ b ≠ v j := fun j => ⟨fun h => hbA (h ▸ huA j), hc j⟩
    have : x1 b = true := by rw [hz1 b hz, ← hz2 b hz]; exact hb
    exact indep G x1 hx1 a b hab ha this
  obtain ⟨j, rfl⟩ := h1
  obtain ⟨l, rfl⟩ := h2
  by_cases hjl : j = l
  · subst hjl; exact ⟨j, rfl, rfl⟩
  · exfalso
    have m1 : v l ∈ edgeNbhd G s(u j, v j) := by
      unfold edgeNbhd
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr ⟨u j, by simp, hab⟩⟩
    have m2 : v l ∈ edgeNbhd G s(u l, v l) := by
      unfold edgeNbhd
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl (by simp)⟩
    exact Finset.disjoint_left.1 (hdisj j l hjl) m1 m2

end CCDD

open DDNNFNeg CCDD in
theorem solution {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Sym2 (Fin n) → Fin 3) (hc : IsProperEdgeColoring G c)
    (A : Finset (Fin n)) (R : Set (Fin n → Bool)) (hR : IsRectangle A R)
    (hR0 : ∀ x ∈ R, fG G c x = false)
    (u v : Fin k → Fin n) (huA : ∀ i, u i ∈ A) (hvA : ∀ i, v i ∉ A)
    (hadj : ∀ i, G.Adj (u i) (v i)) (col : Fin 3) (hcol : ∀ i, c s(u i, v i) = col)
    (hdisj : ∀ i j, i ≠ j → Disjoint (edgeNbhd G s(u i, v i)) (edgeNbhd G s(u j, v j)))
    (z : Fin n → Bool) (i : Fin k) (hfree : IsFree G s(u i, v i) z) :
    ∃ w ∈ s(u i, v i), ∀ x ∈ indepSets G, x ∈ R →
      (∀ t, (∀ j, t ≠ u j ∧ t ≠ v j) → x t = z t) → x w = false := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨x1, hx1, hx1R, hz1, hu⟩ := hcon (u i) (by simp)
  obtain ⟨x2, hx2, hx2R, hz2, hv⟩ := hcon (v i) (by simp)
  replace hu : x1 (u i) = true := by simpa using hu
  replace hv : x2 (v i) = true := by simpa using hv
  set y : Fin n → Bool := fun a => if a ∈ A then x1 a else x2 a with hy
  have hyR : y ∈ R := mix_mem A R hR x1 x2 hx1R hx2R
  have hf := hR0 y hyR
  have hyu : y (u i) = true := by simp only [hy, if_pos (huA i)]; exact hu
  have hyv : y (v i) = true := by simp only [hy, if_neg (hvA i)]; exact hv
  -- every edge inside y has colour `col`
  have key : ∀ a b, G.Adj a b → y a = true → y b = true → c s(a, b) = col := by
    intro a b hab ha hb
    by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A
    · simp only [hy, if_pos haA] at ha; simp only [hy, if_pos hbA] at hb
      exact (indep G x1 hx1 a b hab ha hb).elim
    · simp only [hy, if_pos haA] at ha; simp only [hy, if_neg hbA] at hb
      obtain ⟨j, rfl, rfl⟩ := cross G A u v huA hvA hdisj z x1 x2 hx1 hx2 hz1 hz2 a b hab haA hbA ha hb
      exact hcol j
    · simp only [hy, if_neg haA] at ha; simp only [hy, if_pos hbA] at hb
      obtain ⟨j, rfl, rfl⟩ :=
        cross G A u v huA hvA hdisj z x1 x2 hx1 hx2 hz1 hz2 b a hab.symm hbA haA hb ha
      rw [Sym2.eq_swap]; exact hcol j
    · simp only [hy, if_neg haA] at ha; simp only [hy, if_neg hbA] at hb
      exact (indep G x2 hx2 a b hab ha hb).elim
  have htrue : fG G c y = true := by
    unfold fG
    rw [decide_eq_true_eq]
    refine ⟨⟨s(u i, v i), by simpa using hadj i, ?_⟩, ?_⟩
    · intro w hw
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact hyu
      · exact hyv
    · have hsub : (Finset.univ.filter fun col' : Fin 3 => HasColor G c y col') ⊆ {col} := by
        intro col' hcol'
        rw [Finset.mem_filter] at hcol'
        obtain ⟨e, he, hall, hce⟩ := hcol'.2
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := by simpa using he
          rw [Finset.mem_singleton, ← hce]
          exact key a b hab (hall a (by simp)) (hall b (by simp))
      exact (Finset.card_le_card hsub).trans (by simp)
  rw [hf] at htrue
  exact Bool.false_ne_true htrue
