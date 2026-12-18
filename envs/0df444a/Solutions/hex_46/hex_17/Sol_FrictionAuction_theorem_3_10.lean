-- Prove2me | solution 1 for FrictionAuction.theorem_3_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:21:33.158209+00:00
-- url     : https://prove2.me/submissions/f69735f0-ef7d-43c5-bb8d-6fd39511457e

import Theorems.hex_ed.hex_52.Thm_FrictionAuction_requirement_rank_complement
import Theorems.hex_f7.hex_a6.Thm_FrictionAuction_proposition_3_8
import Definitions.hex_fb.hex_2f.Def_FrictionAuction_Algorithm1

open FrictionAuction Finset
private def leastMin {M : Type} (f : Finset M → ℤ) (X : Finset M) : Prop :=
  (∀ W, f X ≤ f W) ∧ ∀ W, (∀ Y, f W ≤ f Y) → X ⊆ W

private lemma dualCrit {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : 0 ≤ p) (X : Finset M) :
    IsMinMaxOverDemanded mk p X ↔ leastMin (fun W => setSum mk.s W + rankMinTot mk (univ \ W) p) X := by
  let f := fun W => setSum mk.s W + rankMinTot mk (univ \ W) p
  have he W : overDemand mk W p = rankMinTot mk univ p - f W := by
    simp [overDemand,requirement_rank_complement mk p hp,rankMinTot,sum_sub_distrib,f]
    ring
  unfold IsMinMaxOverDemanded leastMin
  simp only [he,sub_le_sub_iff_left]
  rfl

private lemma splitCrit {M : Type} [DecidableEq M] (X : Finset M)
    (f g F : Finset M → ℤ) (hs : ∀ W, F W = f (W ∩ X) + g (W \ X))
    (hg : ∀ W, g ∅ ≤ g (W \ X)) :
    leastMin F X ↔ ∀ A ⊆ X, A ≠ X → f X < f A := by
  have hx : F X = f X + g ∅ := by simpa using hs X
  constructor
  · rintro ⟨hl,hm⟩ A hA hne
    have ha : F A = f A + g ∅ := by simpa [inter_eq_left.mpr hA,sdiff_eq_empty_iff_subset.mpr hA] using hs A
    have hlt : F X < F A := lt_of_le_of_ne (hl A) (fun eq => hne (Subset.antisymm hA (hm A (fun Y => eq ▸ hl Y))))
    omega
  · intro H
    have hf W : f X ≤ f (W ∩ X) := by
      by_cases h : W ∩ X = X
      · rw [h]
      · exact (H _ inter_subset_right h).le
    refine ⟨fun W => by linarith [hs W,hf W,hg W],fun W hW => ?_⟩
    by_contra hn
    have hne : W ∩ X ≠ X := fun eq => hn (eq ▸ inter_subset_left)
    linarith [H _ inter_subset_right hne,hW X,hs W,hg W]

theorem solution {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p d : M → ℝ) (hp : ∀ j, 0 ≤ p j) (hd : ∀ j, 0 ≤ d j) (Xs : Finset M)
    (hXs : IsMinMaxOverDemanded mk p Xs) (hsupp : posSupp d = Xs) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      (LSC mk p d ↔
        ∀ X ⊆ Xs, X ≠ Xs →
          setSum mk.s Xs + rankMinTot mk (Xs \ Xs) (p + ε • d) <
            setSum mk.s X + rankMinTot mk (Xs \ X) (p + ε • d)) ∧
      ((∀ X ⊆ Xs, X ≠ Xs →
          setSum mk.s Xs + rankMinTot mk (Xs \ Xs) (p + ε • d) <
            setSum mk.s X + rankMinTot mk (Xs \ X) (p + ε • d)) ↔
        ∀ X ⊆ Xs, X.Nonempty → setSum mk.s X < rankMinTot mk X (p + ε • d)) := by
  classical
  obtain ⟨δ,hδ,H⟩ := proposition_3_8 mk p d hp hd
  rw [hsupp] at H
  let P := fun e : ℝ => p + e • d
  have pos (e) (he : 0 ≤ e) : 0 ≤ P e := fun j => add_nonneg (hp j) (mul_nonneg he (hd j))
  let C := univ \ Xs
  let F := fun (e : ℝ) W => setSum mk.s W + rankMinTot mk (univ \ W) (P e)
  let f := fun (e : ℝ) W => setSum mk.s W + rankMinTot mk (Xs \ W) (P e)
  let g := fun W => setSum mk.s W + rankMinTot mk (C \ W) p
  have crit (e) (he : 0 < e) (he' : e < δ) : IsMinMaxOverDemanded mk (P e) Xs ↔
      ∀ W ⊆ Xs, W ≠ Xs → f e Xs < f e W := by
    rw [dualCrit mk _ (pos e he.le)]
    apply splitCrit Xs (f e) g (F e)
    · intro W
      let A := W ∩ Xs
      let B := W \ Xs
      have hab : A ∪ B = W := by ext j; by_cases h : j ∈ Xs <;> simp [A,B,h]
      have hdis : Disjoint A B := disjoint_left.mpr fun j hj hk => (mem_sdiff.mp hk).2 (mem_inter.mp hj).2
      have hsum : setSum mk.s W = setSum mk.s A + setSum mk.s B := hab ▸ sum_union hdis
      have HC := ((H e he he').2.1 (Xs \ A) (C \ B) sdiff_subset sdiff_subset).1
      have eq : (Xs \ A) ∪ (C \ B) = univ \ W := by ext j; simp [A,B,C]; tauto
      rw [eq] at HC
      change setSum mk.s W + _ = (setSum mk.s A + _) + (setSum mk.s B + _)
      rw [hsum,HC]; ring
    · intro W
      let B := W \ Xs
      have hm := ((dualCrit mk p hp Xs).mp hXs).1 (Xs ∪ B)
      have hdis : Disjoint Xs B := disjoint_left.mpr fun j hj hk => (mem_sdiff.mp hk).2 hj
      have hadd : setSum mk.s (Xs ∪ B) = setSum mk.s Xs + setSum mk.s B := sum_union hdis
      have eq : univ \ (Xs ∪ B) = C \ B := by ext; simp [C]
      change setSum mk.s Xs + rankMinTot mk C p ≤ setSum mk.s (Xs ∪ B) + rankMinTot mk (univ \ (Xs ∪ B)) p at hm
      rw [hadd,eq] at hm
      simpa [g,setSum, B] using (show rankMinTot mk C p ≤ setSum mk.s B + rankMinTot mk (C \ B) p by linarith)
  have constRank e e' (he : 0 < e) (heδ : e < δ) (he' : 0 < e') (heδ' : e' < δ) (S) :
      rankMinTot mk S (P e) = rankMinTot mk S (P e') := by
    apply sum_congr rfl
    intro i _
    have eq := ((H e he heδ).2.2 i).trans ((H e' he' heδ').2.2 i).symm
    unfold rankMin
    rw [show minDemand mk i (P e) = minDemand mk i (P e') from eq]
  have hzero (e) : rankMinTot mk (Xs \ Xs) (P e) = 0 := by
    simp only [sdiff_self,rankMinTot]
    apply sum_eq_zero
    intro i _
    unfold rankMin finMax
    split
    · rename_i hn
      obtain ⟨x,_,hx⟩ := exists_mem_eq_sup' hn (fun x => setSum x ∅)
      exact hx.trans (by simp [setSum])
    · rfl
  refine ⟨δ,hδ,fun e he heδ => ⟨?_,?_⟩⟩
  · change LSC mk p d ↔ ∀ W ⊆ Xs, W ≠ Xs → f e Xs < f e W
    constructor
    · rintro ⟨_,a,ha,Hl⟩
      obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hδ ha)
      have hrδ := hr'.trans_le (min_le_left ..)
      have H' := (crit r hr hrδ).mp (hsupp ▸ Hl r hr.le (hr'.trans_le (min_le_right ..)))
      intro W hW hn
      simpa only [f,constRank r e hr hrδ he heδ] using H' W hW hn
    · intro Hb
      refine ⟨hd,δ,hδ,fun r hr hrδ => ?_⟩
      rw [hsupp]
      rcases hr.eq_or_lt with h | h
      · simpa [← h] using hXs
      · apply (crit r h hrδ).mpr
        intro W hW hn
        simpa only [f,constRank e r he heδ h hrδ] using Hb W hW hn
  · rw [hzero,add_zero]
    constructor
    · intro H' W hW hn
      have hproper : Xs \ W ≠ Xs := by
        obtain ⟨j,hj⟩ := hn
        intro eq
        exact (mem_sdiff.mp (show j ∈ Xs \ W by rw [eq]; exact hW hj)).2 hj
      have hh := H' (Xs \ W) sdiff_subset hproper
      have eq : Xs \ (Xs \ W) = W := by ext j; simp; grind
      rw [eq] at hh
      have add : setSum mk.s (Xs \ W) + setSum mk.s W = setSum mk.s Xs := sum_sdiff hW
      omega
    · intro H' W hW hn
      have hne : (Xs \ W).Nonempty := nonempty_iff_ne_empty.mpr (fun h =>
        hn (Subset.antisymm hW (sdiff_eq_empty_iff_subset.mp h)))
      have add : setSum mk.s (Xs \ W) + setSum mk.s W = setSum mk.s Xs := sum_sdiff hW
      linarith [H' (Xs \ W) sdiff_subset hne]
