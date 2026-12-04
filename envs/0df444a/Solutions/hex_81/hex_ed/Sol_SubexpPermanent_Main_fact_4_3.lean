-- Prove2me | solution 1 for SubexpPermanent.Main.fact_4_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T16:23:41.78389+00:00
-- url     : https://prove2.me/submissions/a3eb7acd-cf0e-470c-9150-637e49b6f670

import Mathlib
import Definitions.hex_b1.hex_bb.Def_SubexpPermanent_Main_Matchings

open SubexpPermanent.Main

namespace Fact43Aux

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma weight_nonneg (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    (U : Finset V) (M : Finset (Sym2 V)) (hM : M ∈ matchingsOn G U) : 0 ≤ matchingWeight w M := by
  unfold matchingWeight
  apply Finset.prod_nonneg
  intro e he
  simp only [matchingsOn, Finset.mem_filter, Finset.mem_powerset] at hM
  have := hM.1 he
  simp only [edgesOn, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact (hw e this.1).le

lemma Z_pos (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    (U : Finset V) : 0 < matchingZ G w U := by
  have h0 : (∅ : Finset (Sym2 V)) ∈ matchingsOn G U := by
    simp [matchingsOn, IsMatchingSet]
  have := Finset.single_le_sum (fun M hM => weight_nonneg G w hw U M hM) h0
  simp only [matchingWeight, Finset.prod_empty] at this
  unfold matchingZ matchingWeight
  linarith

lemma Z_empty (G : SimpleGraph V) (w : Sym2 V → ℝ) : matchingZ G w ∅ = 1 := by
  have : matchingsOn G (∅ : Finset V) = {∅} := by
    ext M
    simp only [matchingsOn, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨h, -⟩
      apply Finset.eq_empty_of_forall_notMem
      intro e he
      have := h he
      simp only [edgesOn, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty] at this
      induction e using Sym2.ind with
      | _ x y => exact this.2 x (Sym2.mem_mk_left x y)
    · rintro rfl
      simp [IsMatchingSet]
  simp [matchingZ, this, matchingWeight]

lemma uncovered_sum (G : SimpleGraph V) (w : Sym2 V → ℝ) (U : Finset V) (v : V) :
    ∑ M ∈ (matchingsOn G U).filter (fun M => ¬ Covers M v), matchingWeight w M =
      matchingZ G w (U.erase v) := by
  unfold matchingZ
  congr 1
  ext M
  simp only [matchingsOn, Finset.mem_filter, Finset.mem_powerset, Covers, not_exists, not_and]
  constructor
  · rintro ⟨⟨hsub, hm⟩, hc⟩
    refine ⟨fun e he => ?_, hm⟩
    have := hsub he
    simp only [edgesOn, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
    refine ⟨this.1, fun x hx => Finset.mem_erase.2 ⟨?_, this.2 x hx⟩⟩
    rintro rfl
    exact hc e he hx
  · rintro ⟨hsub, hm⟩
    refine ⟨⟨fun e he => ?_, hm⟩, fun e he hx => ?_⟩
    · have := hsub he
      simp only [edgesOn, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
      exact ⟨this.1, fun x hx => (Finset.mem_erase.1 (this.2 x hx)).2⟩
    · have := hsub he
      simp only [edgesOn, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact (Finset.mem_erase.1 (this.2 v hx)).1 rfl

lemma q_eq (G : SimpleGraph V) (w : Sym2 V → ℝ) (U : Finset V) (v : V) :
    unmatchedProb G w U v = matchingZ G w (U.erase v) / matchingZ G w U := by
  unfold unmatchedProb
  rw [uncovered_sum]

lemma edge_sum (G : SimpleGraph V) (w : Sym2 V → ℝ) (U : Finset V) (u v : V) (huv : G.Adj u v)
    (hu : u ∈ U) (hv : v ∈ U) :
    ∑ M ∈ (matchingsOn G U).filter (fun M => s(u, v) ∈ M), matchingWeight w M =
      w s(u, v) * matchingZ G w ((U.erase u).erase v) := by
  unfold matchingZ
  rw [Finset.mul_sum]
  have hne : u ≠ v := huv.ne
  have he : s(u, v) ∈ G.edgeSet := huv
  apply Finset.sum_nbij' (fun M => M.erase s(u, v)) (fun M => insert s(u, v) M)
  · intro M hM
    simp only [matchingsOn, Finset.mem_filter, Finset.mem_powerset] at hM ⊢
    obtain ⟨⟨hsub, hm⟩, hin⟩ := hM
    refine ⟨fun f hf => ?_, fun a ha b hb hab => hm a (Finset.mem_of_mem_erase ha) b
      (Finset.mem_of_mem_erase hb) hab⟩
    obtain ⟨hfe, hfM⟩ := Finset.mem_erase.1 hf
    have := hsub hfM
    simp only [edgesOn, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
    refine ⟨this.1, fun x hx => ?_⟩
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, this.2 x hx⟩⟩
    · rintro rfl
      exact hm _ hin _ hfM (Ne.symm hfe) x (Sym2.mem_mk_right _ _) hx
    · rintro rfl
      exact hm _ hin _ hfM (Ne.symm hfe) x (Sym2.mem_mk_left _ _) hx
  · intro M hM
    simp only [matchingsOn, Finset.mem_filter, Finset.mem_powerset] at hM ⊢
    obtain ⟨hsub, hm⟩ := hM
    have hW : ∀ f ∈ M, ∀ x ∈ f, x ≠ u ∧ x ≠ v ∧ x ∈ U := by
      intro f hf x hx
      have := hsub hf
      simp only [edgesOn, Finset.mem_filter, Finset.mem_univ, true_and] at this
      have h2 := this.2 x hx
      simp only [Finset.mem_erase] at h2
      exact ⟨h2.2.1, h2.1, h2.2.2⟩
    refine ⟨⟨fun f hf => ?_, ?_⟩, Finset.mem_insert_self _ _⟩
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · simp only [edgesOn, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨he, fun x hx => ?_⟩
        rcases Sym2.mem_iff.1 hx with rfl | rfl <;> assumption
      · simp only [edgesOn, Finset.mem_filter, Finset.mem_univ, true_and]
        have := hsub hf
        simp only [edgesOn, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact ⟨this.1, fun x hx => (hW f hf x hx).2.2⟩
    · intro a ha b hb hab x hxa hxb
      rcases Finset.mem_insert.1 ha with rfl | ha <;> rcases Finset.mem_insert.1 hb with rfl | hb
      · exact hab rfl
      · rcases Sym2.mem_iff.1 hxa with h | h
        · exact (hW b hb _ hxb).1 h
        · exact (hW b hb _ hxb).2.1 h
      · rcases Sym2.mem_iff.1 hxb with h | h
        · exact (hW a ha _ hxa).1 h
        · exact (hW a ha _ hxa).2.1 h
      · exact hm a ha b hb hab x hxa hxb
  · intro M hM
    simp only [Finset.mem_filter] at hM
    exact Finset.insert_erase hM.2
  · intro M hM
    simp only [matchingsOn, Finset.mem_filter, Finset.mem_powerset] at hM
    apply Finset.erase_insert
    intro h
    have := hM.1 h
    simp only [edgesOn, Finset.mem_filter, Finset.mem_univ, true_and] at this
    have h2 := this.2 u (Sym2.mem_mk_left _ _)
    simp at h2
  · intro M hM
    simp only [Finset.mem_filter] at hM
    simp only [matchingWeight]
    exact (Finset.mul_prod_erase M w hM.2).symm

lemma Z_split (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) (u : V) :
    matchingZ G w Finset.univ = matchingZ G w (Finset.univ.erase u) +
      ∑ v ∈ Finset.univ.filter (G.Adj u),
        w s(u, v) * matchingZ G w ((Finset.univ.erase u).erase v) := by
  set S := matchingsOn G (Finset.univ : Finset V)
  have h1 : matchingZ G w Finset.univ =
      ∑ M ∈ S.filter (fun M => ¬ Covers M u), matchingWeight w M +
      ∑ M ∈ S.filter (fun M => Covers M u), matchingWeight w M := by
    unfold matchingZ
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not S _ _).symm
  rw [h1, uncovered_sum]
  congr 1
  have h2 : ∀ M ∈ S, (if Covers M u then matchingWeight w M else 0) =
      ∑ v ∈ Finset.univ.filter (G.Adj u),
        (if s(u, v) ∈ M then matchingWeight w M else 0) := by
    intro M hM
    simp only [S, matchingsOn, Finset.mem_filter, Finset.mem_powerset] at hM
    obtain ⟨hsub, hm⟩ := hM
    by_cases hc : Covers M u
    · rw [if_pos hc]
      obtain ⟨e, heM, hue⟩ := hc
      obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.1 hue
      have hadj : G.Adj u v := by
        have := hsub heM
        simp only [edgesOn, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this.1
      rw [Finset.sum_eq_single_of_mem v (by simpa using hadj)]
      · rw [if_pos heM]
      · intro v' _ hv'
        rw [if_neg]
        intro h'
        refine hm _ h' _ heM ?_ u (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        intro heq
        exact hv' (Sym2.congr_right.1 heq)
    · rw [if_neg hc]
      symm
      apply Finset.sum_eq_zero
      intro v _
      rw [if_neg]
      intro h'
      exact hc ⟨_, h', Sym2.mem_mk_left _ _⟩
  rw [Finset.sum_filter, Finset.sum_congr rfl h2, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  rw [← Finset.sum_filter]
  exact edge_sum G w _ u v (by simpa using hv) (Finset.mem_univ _) (Finset.mem_univ _)

end Fact43Aux

open Fact43Aux in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    (∀ u : V,
      SubexpPermanent.Main.unmatchedProb G w Finset.univ u =
          SubexpPermanent.Main.matchingZ G w (Finset.univ.erase u) /
            SubexpPermanent.Main.matchingZ G w Finset.univ ∧
      SubexpPermanent.Main.unmatchedProb G w Finset.univ u =
          (1 + ∑ v ∈ Finset.univ.filter (G.Adj u),
              w s(u, v) * SubexpPermanent.Main.unmatchedProb G w (Finset.univ.erase u) v)⁻¹ ∧
      ∀ v : V, G.Adj u v →
        SubexpPermanent.Main.edgeProb G w Finset.univ s(u, v) =
          w s(u, v) * SubexpPermanent.Main.unmatchedProb G w Finset.univ u *
            SubexpPermanent.Main.unmatchedProb G w (Finset.univ.erase u) v) ∧
    ∀ ord : Fin (Fintype.card V) ≃ V,
      Real.log (SubexpPermanent.Main.matchingZ G w Finset.univ) =
        -∑ j : Fin (Fintype.card V),
          Real.log (SubexpPermanent.Main.unmatchedProb G w
            (Finset.univ \ (Finset.univ.filter (fun i : Fin (Fintype.card V) => i < j)).image ord)
            (ord j)) := by
  refine ⟨fun u => ⟨q_eq G w _ u, ?_, ?_⟩, ?_⟩
  · have hZ := Z_pos G w hw (Finset.univ : Finset V)
    have hZu := Z_pos G w hw (Finset.univ.erase u)
    rw [q_eq, Z_split G w u]
    have : ∀ v ∈ Finset.univ.filter (G.Adj u),
        w s(u, v) * unmatchedProb G w (Finset.univ.erase u) v =
          w s(u, v) * matchingZ G w ((Finset.univ.erase u).erase v) /
            matchingZ G w (Finset.univ.erase u) := by
      intro v _
      rw [q_eq, mul_div_assoc]
    rw [Finset.sum_congr rfl this, ← Finset.sum_div]
    field_simp
  · intro v huv
    have hZ := Z_pos G w hw (Finset.univ : Finset V)
    have hZu := Z_pos G w hw (Finset.univ.erase u)
    unfold edgeProb
    rw [edge_sum G w _ u v huv (Finset.mem_univ _) (Finset.mem_univ _), q_eq, q_eq]
    field_simp
  · intro ord
    let T : ℕ → Finset V := fun k =>
      Finset.univ \ (Finset.univ.filter (fun i : Fin (Fintype.card V) => i.val < k)).image ord
    have hT : ∀ j : Fin (Fintype.card V),
        Finset.univ \ (Finset.univ.filter (fun i : Fin (Fintype.card V) => i < j)).image ord = T j.val := by
      intro j
      simp only [T, Fin.lt_def]
    have hTs : ∀ j : Fin (Fintype.card V), (T j.val).erase (ord j) = T (j.val + 1) := by
      intro j
      ext x
      obtain ⟨y, rfl⟩ := ord.surjective x
      simp only [T, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image,
        Finset.mem_filter, true_and, ord.injective.eq_iff, exists_eq_right, ne_eq]
      rw [Fin.ext_iff]
      omega
    have hT0 : T 0 = Finset.univ := by simp [T]
    have hTn : T (Fintype.card V) = ∅ := by
      ext x
      obtain ⟨y, rfl⟩ := ord.surjective x
      simp [T]
    have key : ∀ j : Fin (Fintype.card V),
        Real.log (unmatchedProb G w (T j.val) (ord j)) =
          Real.log (matchingZ G w (T (j.val + 1))) - Real.log (matchingZ G w (T j.val)) := by
      intro j
      rw [q_eq, hTs, Real.log_div (Z_pos G w hw _).ne' (Z_pos G w hw _).ne']
    simp_rw [hT, key]
    rw [Fin.sum_univ_eq_sum_range (fun k => Real.log (matchingZ G w (T (k + 1))) -
      Real.log (matchingZ G w (T k))), Finset.sum_range_sub (fun k => Real.log (matchingZ G w (T k))), hTn, hT0, Z_empty, Real.log_one]
    ring
