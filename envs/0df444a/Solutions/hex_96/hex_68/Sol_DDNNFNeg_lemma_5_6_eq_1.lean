-- Prove2me | solution 1 for DDNNFNeg.lemma_5_6_eq_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:52:04.529992+00:00
-- url     : https://prove2.me/submissions/0e2050f3-647b-4e86-9101-1119e925b9bc

import Mathlib
import Definitions.hex_48.hex_a2.Def_DDNNFNeg_IsFree
import Definitions.hex_73.hex_72.Def_DDNNFNeg_indepSets

namespace CCDD6
open DDNNFNeg

variable {n : ℕ}

/-- `D = N(e) \ e` -/
def Dset (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Sym2 (Fin n)) : Finset (Fin n) :=
  (edgeNbhd G e).filter (fun t => t ∉ e)

/-- zero out `D` -/
def zeroD (D : Finset (Fin n)) (x : Fin n → Bool) : Fin n → Bool :=
  fun t => if t ∈ D then false else x t

theorem Dset_card (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (a b : Fin n) (hab : G.Adj a b) : (Dset G s(a, b)).card ≤ 4 := by
  have hsub : Dset G s(a, b) ⊆ (G.neighborFinset a).erase b ∪ (G.neighborFinset b).erase a := by
    intro t ht
    unfold Dset edgeNbhd at ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff] at ht
    obtain ⟨h1, h2⟩ := ht
    push_neg at h2
    rcases h1 with h1 | ⟨w, hw, hwt⟩
    · exact absurd h1 (by tauto)
    · rcases hw with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨h2.2, by simpa using hwt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨h2.1, by simpa using hwt⟩)
  have h1 : ((G.neighborFinset a).erase b).card = 2 := by
    rw [Finset.card_erase_of_mem (by simpa using hab), G.card_neighborFinset_eq_degree, hreg a]
  have h2 : ((G.neighborFinset b).erase a).card = 2 := by
    rw [Finset.card_erase_of_mem (by simpa using hab.symm), G.card_neighborFinset_eq_degree,
      hreg b]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ = 4 := by rw [h1, h2]

theorem zeroD_indep (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : Finset (Fin n))
    (x : Fin n → Bool) (hx : x ∈ indepSets G) : zeroD D x ∈ indepSets G := by
  unfold indepSets at hx ⊢
  rw [Finset.mem_filter] at hx ⊢
  refine ⟨Finset.mem_univ _, fun a b hab h => hx.2 a b hab ⟨?_, ?_⟩⟩
  · have := h.1; unfold zeroD at this; split_ifs at this; exact this
  · have := h.2; unfold zeroD at this; split_ifs at this; exact this

theorem zeroD_free (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Sym2 (Fin n))
    (x : Fin n → Bool) : IsFree G e (zeroD (Dset G e) x) := by
  intro t ht hte
  unfold zeroD
  have : t ∈ Dset G e := Finset.mem_filter.2 ⟨ht, hte⟩
  rw [if_pos this]

theorem zeroD_free_other (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e e' : Sym2 (Fin n))
    (hd : Disjoint (edgeNbhd G e') (edgeNbhd G e)) (x : Fin n → Bool) :
    IsFree G e' (zeroD (Dset G e) x) ↔ IsFree G e' x := by
  have key : ∀ t ∈ edgeNbhd G e', zeroD (Dset G e) x t = x t := by
    intro t ht
    unfold zeroD
    rw [if_neg]
    intro h
    exact Finset.disjoint_left.1 hd ht (Finset.mem_filter.1 h).1
  unfold IsFree
  constructor
  · intro h t ht hte; rw [← key t ht]; exact h t ht hte
  · intro h t ht hte; rw [key t ht]; exact h t ht hte

theorem fibre_card (D : Finset (Fin n)) (s : Finset (Fin n → Bool)) (a : Fin n → Bool) :
    (s.filter (fun x => zeroD D x = a)).card ≤ 2 ^ D.card := by
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun x => D.filter (fun t => x t = true)) ?_ ?_
  · intro x _; exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
  · intro x1 h1 x2 h2 heq
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at h1 h2
    funext t
    by_cases ht : t ∈ D
    · have e1 : (t ∈ D.filter fun t => x1 t = true) ↔ (t ∈ D.filter fun t => x2 t = true) := by
        have := heq; simp only at this; rw [this]
      simp only [Finset.mem_filter, ht, true_and] at e1
      cases h : x1 t <;> cases h' : x2 t <;> simp_all
    · have e1 := congrFun (h1.2.trans h2.2.symm) t
      unfold zeroD at e1
      rwa [if_neg ht, if_neg ht] at e1

end CCDD6

open DDNNFNeg CCDD6 in
theorem solution {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (u v : Fin k → Fin n) (hadj : ∀ i, G.Adj (u i) (v i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (edgeNbhd G s(u i, v i)) (edgeNbhd G s(u j, v j)))
    (i : Fin k) (y : Fin k → Bool) :
    ((indepSets G).filter (fun x => ∀ j < i, decide (IsFree G s(u j, v j) x) = y j)).card ≤
      16 * ((indepSets G).filter (fun x =>
        (∀ j < i, decide (IsFree G s(u j, v j) x) = y j) ∧ IsFree G s(u i, v i) x)).card := by
  classical
  set D := Dset G s(u i, v i)
  set S := (indepSets G).filter (fun x => ∀ j < i, decide (IsFree G s(u j, v j) x) = y j)
  have hD : D.card ≤ 4 := Dset_card G hreg _ _ (hadj i)
  have h1 : S.card ≤ 16 * (S.image (zeroD D)).card := by
    refine Finset.card_le_mul_card_image S 16 fun a _ => ?_
    exact (fibre_card D S a).trans
      (by calc 2 ^ D.card ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hD
            _ = 16 := by norm_num)
  refine h1.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro a ha
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
  rw [Finset.mem_filter] at hx ⊢
  refine ⟨zeroD_indep G D x hx.1, fun j hj => ?_, zeroD_free G _ x⟩
  rw [← hx.2 j hj]
  exact decide_eq_decide.2 (zeroD_free_other G _ _ (hdisj j i (ne_of_lt hj)) x)
