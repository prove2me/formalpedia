-- Prove2me | solution 1 for FTConnOracle.Main.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:20:32.113702+00:00
-- url     : https://prove2.me/submissions/b80628a6-8ad1-4e18-a798-d690fe70982d

import Definitions.hex_47.hex_c0.Def_FTConnOracle_Main_Expander
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open FTConnOracle.Main

namespace A179Expander

theorem cut_pos {n r : ℕ} (B : Fin n → Finset (Fin r))
    (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (i j : Fin r) :
    0 < cutMatrix B G S i j ↔
      ∃ u ∈ S, ∃ v, v ∉ S ∧ G.Adj u v ∧ i ∈ B u ∧ j ∈ B v := by
  classical
  have hnonneg : ∀ u v : Fin n, 0 ≤ col B u i * col B v j := by
    intro u v
    unfold col
    split_ifs <;> norm_num
  have hentry : cutMatrix B G S i j =
      ∑ u ∈ S, ∑ v ∈ Finset.univ.filter (fun v => v ∉ S ∧ G.Adj u v),
        col B u i * col B v j := by
    simp [cutMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [hentry, Finset.sum_pos_iff_of_nonneg (by
    intro u hu
    exact Finset.sum_nonneg (fun v hv => hnonneg u v))]
  simp_rw [Finset.sum_pos_iff_of_nonneg (fun v _ => hnonneg _ v)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hcol : ∀ u v : Fin n,
      0 < col B u i * col B v j ↔ i ∈ B u ∧ j ∈ B v := by
    intro u v
    unfold col
    split_ifs <;> simp_all
  simp_rw [hcol]
  aesop

theorem empty_of_nbhd_empty {n r ℓ : ℕ} (B : Fin n → Finset (Fin r))
    (hℓ : 1 ≤ ℓ) (hreg : IsLeftRegular B ℓ) (U : Finset (Fin n))
    (h : nbhd B U = ∅) : U = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  have hpos : 0 < (B u).card := by rw [hreg u]; omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  have hm : j ∈ nbhd B U := Finset.mem_biUnion.mpr ⟨u, hu, hj⟩
  simpa [h] using hm

theorem smaller_large {n r ℓ t : ℕ} (B : Fin n → Finset (Fin r))
    (hB : IsLosslessExpander B ℓ t) (U V : Finset (Fin n))
    (hdisj : Disjoint U V) (hne : U.Nonempty)
    (heq : nbhd B U = nbhd B V) (hsize : U.card ≤ V.card) : t < U.card := by
  classical
  by_contra h
  have hsmall : U.card ≤ t := by omega
  obtain ⟨W, hWV, hWcard⟩ := Finset.exists_subset_card_eq hsize
  have hUW : Disjoint U W := hdisj.mono_right hWV
  have hcard : (U ∪ W).card = 2 * U.card := by
    rw [Finset.card_union_of_disjoint hUW, hWcard]
    omega
  have hsub : nbhd B (U ∪ W) ⊆ nbhd B U := by
    intro j hj
    obtain ⟨v, hv, hj⟩ := Finset.mem_biUnion.mp hj
    rcases Finset.mem_union.mp hv with hv | hv
    · exact Finset.mem_biUnion.mpr ⟨v, hv, hj⟩
    · rw [heq]
      exact Finset.mem_biUnion.mpr ⟨v, hWV hv, hj⟩
  have hbound : (nbhd B (U ∪ W)).card ≤ U.card * ℓ := by
    exact (Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le_card_mul U B ℓ (fun v _ => (hB.2.1 v).le))
  have hex := hB.2.2 (U ∪ W) (by rw [hcard]; omega)
  have hb : ((nbhd B (U ∪ W)).card : ℝ) ≤ (U.card : ℝ) * (ℓ : ℝ) := by
    exact_mod_cast hbound
  rw [hcard] at hex
  push_cast at hex
  have hp : 0 < (ℓ : ℝ) * (U.card : ℝ) := mul_pos
    (by exact_mod_cast (show 0 < ℓ by have := hB.1; omega))
    (by exact_mod_cast Finset.card_pos.mpr hne)
  nlinarith

theorem equal_nbhd_large {n r ℓ t : ℕ} (B : Fin n → Finset (Fin r))
    (hB : IsLosslessExpander B ℓ t) (U V : Finset (Fin n))
    (hdisj : Disjoint U V) (heq : nbhd B U = nbhd B V) :
    (U = ∅ ∧ V = ∅) ∨ (t < U.card ∧ t < V.card) := by
  classical
  by_cases hU : U = ∅
  · left
    refine ⟨hU, empty_of_nbhd_empty B hB.1 hB.2.1 V ?_⟩
    rw [← heq, hU]
    simp [nbhd]
  by_cases hV : V = ∅
  · have : U = ∅ := empty_of_nbhd_empty B hB.1 hB.2.1 U (by
      rw [heq, hV]; simp [nbhd])
    exact (hU this).elim
  right
  rcases le_total U.card V.card with huv | hvu
  · have h := smaller_large B hB U V hdisj
      (Finset.nonempty_iff_ne_empty.mpr hU) heq huv
    exact ⟨h, h.trans_le huv⟩
  · have h := smaller_large B hB V U hdisj.symm
      (Finset.nonempty_iff_ne_empty.mpr hV) heq.symm hvu
    exact ⟨h.trans_le hvu, h⟩

end A179Expander

theorem solution {n r ℓ t : ℕ} (hn : 2 ≤ n) (B : Fin n → Finset (Fin r))
    (hB : IsLosslessExpander B ℓ t) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (i : Fin r) :
    (nbhd B (Yset B G S i) = Finset.univ.filter (fun j => 0 < cutMatrix B G S i j) ∧
      nbhd B (Xset B G S i) = Finset.univ.filter (fun j => 0 < cutMatrix B G S j i)) ∧
    ((cutMatrix B G S).transpose = cutMatrix B G S →
      nbhd B (Xset B G S i) = nbhd B (Yset B G S i) ∧
        ((Xset B G S i = ∅ ∧ Yset B G S i = ∅) ∨
          (t < (Xset B G S i).card ∧ t < (Yset B G S i).card))) := by
  classical
  have hy : nbhd B (Yset B G S i) =
      Finset.univ.filter (fun j => 0 < cutMatrix B G S i j) := by
    ext j
    simp only [nbhd, Finset.mem_biUnion, Yset, Finset.mem_filter,
      Finset.mem_univ, true_and, leftNbrs, A179Expander.cut_pos]
    constructor
    · rintro ⟨v, ⟨hv, u, hi, hu, hadj⟩, hj⟩
      exact ⟨u, hu, v, hv, hadj.symm, hi, hj⟩
    · rintro ⟨u, hu, v, hv, hadj, hi, hj⟩
      exact ⟨v, ⟨hv, u, hi, hu, hadj.symm⟩, hj⟩
  have hx : nbhd B (Xset B G S i) =
      Finset.univ.filter (fun j => 0 < cutMatrix B G S j i) := by
    ext j
    simp only [nbhd, Finset.mem_biUnion, Xset, Finset.mem_filter,
      Finset.mem_univ, true_and, leftNbrs, A179Expander.cut_pos]
    aesop
  refine ⟨⟨hy, hx⟩, ?_⟩
  intro hsymm
  have heq : nbhd B (Xset B G S i) = nbhd B (Yset B G S i) := by
    rw [hx, hy]
    apply Finset.filter_congr
    intro j hj
    have hentry := congrArg (fun A : Matrix (Fin r) (Fin r) ℤ => A i j) hsymm
    change cutMatrix B G S j i = cutMatrix B G S i j at hentry
    rw [hentry]
  refine ⟨heq, A179Expander.equal_nbhd_large B hB _ _ ?_ heq⟩
  apply Finset.disjoint_left.mpr
  intro v hxv hyv
  have hvS : v ∈ S := (Finset.mem_filter.mp hxv).1
  have hvnS : v ∉ S := (Finset.mem_filter.mp hyv).2.1
  exact hvnS hvS

#check solution
#print axioms solution
