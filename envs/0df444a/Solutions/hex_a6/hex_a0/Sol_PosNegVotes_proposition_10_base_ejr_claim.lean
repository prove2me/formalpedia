-- Prove2me | solution 1 for PosNegVotes.proposition_10_base_ejr_claim
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:22:57.488769+00:00
-- url     : https://prove2.me/submissions/f9860662-a5a1-47ee-835c-6e8682306d59

import Mathlib
import Definitions.hex_66.hex_2f.Def_PosNegVotes_BaseEJR

set_option maxHeartbeats 1800000
open PosNegVotes Finset

private lemma claimForm {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (E : Election V C) (S : Finset V) (hs : S.Nonempty) (hv : S ≠ univ) :
    let n : ℝ := Fintype.card V
    let m : ℝ := Fintype.card C
    let s : ℝ := S.card
    let k : ℝ := E.k
    let a : ℝ := (E.commonApproved S).card
    let d : ℝ := (E.commonDisapproved S).card
    E.baseClaim S = max (d-k) (min (s/n*(a+d))
      (max (a+k-m) (max (s/n*k) (s/(2*n-s)*(d+k))))) := by
  have hsum : (E.commonApproved S).card + (E.commonDisapproved S).card ≤ Fintype.card C := by
    obtain ⟨i, hi⟩ := hs
    have hd : Disjoint (E.commonApproved S) (E.commonDisapproved S) := by
      apply disjoint_left.mpr
      intro c h h'
      exact disjoint_left.mp (E.disjoint_AD i) ((mem_filter.mp h).2 i hi) ((mem_filter.mp h').2 i hi)
    rw [← card_union_of_disjoint hd]; exact card_le_univ _
  have hlt : S.card < Fintype.card V := by
    simpa using card_lt_card (ssubset_univ_iff.mpr hv)
  dsimp only [Election.baseClaim]
  set n := (Fintype.card V : ℝ)
  set s := (S.card : ℝ)
  set m := (Fintype.card C : ℝ)
  set k := (E.k : ℝ)
  set a := ((E.commonApproved S).card : ℝ)
  set d := ((E.commonDisapproved S).card : ℝ)
  have hs' : 0 < s := by unfold s; exact_mod_cast card_pos.mpr hs
  have hn : s < n := by unfold s n; exact_mod_cast hlt
  have hm : a + d ≤ m := by unfold a d m; exact_mod_cast hsum
  have hk : 0 ≤ k := by positivity
  have ha : 0 ≤ a := by positivity
  have hd : 0 ≤ d := by positivity
  have hn' : 0 < n := by linarith
  have hv' : 0 < n-s := by linarith
  have ht : 0 < 2*n-s := by linarith
  have hpart : s/n*k + (n-s)/n*k = k := by field_simp; ring
  have hdiv : 0 < s/n := by positivity
  have hpart' : s/n*d + (n-s)/n*d = d := by field_simp; ring
  have hhigh : n/(n-s)*k ≤ d ↔ k ≤ (n-s)/n*d := by field_simp
  have hmid : s/(2*n-s)*(d+k) = s/n*k + s/(2*n-s)*(d - (n-s)/n*k) := by
    field_simp; ring
  have hdiff : s/n*(a+d) - s/(2*n-s)*(d+k) =
      s/(2*n-s)*((2*n-s)/n*a + (n-s)/n*d - k) := by
    apply mul_left_cancel₀ ht.ne'
    field_simp; ring
  have hdiff' : s/(2*n-s)*(d+k) - (d-k) =
      (2*n)/(2*n-s)*(k-(n-s)/n*d) := by field_simp; ring
  split
  next h =>
    have hh := hhigh.mp h
    have hk' : k ≤ d := by linarith [mul_nonneg hdiv.le hd]
    have hz : s/(2*n-s)*(d+k) ≤ d-k := by
      linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (2*n)/(2*n-s) by positivity) (sub_nonpos.mpr hh)]
    symm; apply max_eq_left; apply min_le_of_right_le
    exact max_le (by linarith) (max_le (by linarith [mul_le_mul_of_nonneg_left hk' hdiv.le]) hz)
  next h =>
    have hh := lt_of_not_ge (mt hhigh.mpr h)
    have hy : d-k ≤ s/n*(a+d) := by linarith [mul_nonneg hdiv.le ha]
    have hz : d-k ≤ s/(2*n-s)*(d+k) := by
      linarith [mul_nonneg (show 0 ≤ (2*n)/(2*n-s) by positivity) (sub_nonneg.mpr hh.le)]
    rw [max_eq_right (le_min hy (le_max_of_le_right (le_max_of_le_right hz)))]
    by_cases hdk : (n-s)/n*k ≤ d
    · have he : s/n*k ≤ s/(2*n-s)*(d+k) := by
        linarith [mul_nonneg (show 0 ≤ s/(2*n-s) by positivity) (sub_nonneg.mpr hdk)]
      rw [max_eq_right he, max_eq_right (show a+k-m ≤ s/(2*n-s)*(d+k) by linarith)]
      by_cases hc : (2*n-s)/n*a + (n-s)/n*d ≥ k
      · rw [if_pos ⟨hdk, (lt_of_not_ge h).le, hc⟩, min_eq_right]
        linarith [mul_nonneg (show 0 ≤ s/(2*n-s) by positivity) (sub_nonneg.mpr hc)]
      · have hnz : s/n*(a+d) < s/(2*n-s)*(d+k) := by
          linarith [mul_neg_of_pos_of_neg (show 0 < s/(2*n-s) by positivity) (sub_neg.mpr (lt_of_not_ge hc))]
        rw [min_eq_left hnz.le, if_neg (by tauto)]
        have hnot : ¬ (a+d ≥ k ∧ d ≤ (n-s)/n*k) := by
          rintro ⟨h₁,h₂⟩
          have hm' := mul_le_mul_of_nonneg_left (show k ≤ a+d from h₁) hdiv.le
          linarith [show s/(2*n-s)*(d+k) = s/n*k by rw [le_antisymm h₂ hdk] at hmid ⊢; linarith]
        rw [if_neg (by tauto), if_neg (by tauto), add_comm d a]
    · have he : s/(2*n-s)*(d+k) ≤ s/n*k := by
        linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ s/(2*n-s) by positivity)
          (sub_nonpos.mpr (lt_of_not_ge hdk).le)]
      rw [max_eq_left he, if_neg (by tauto)]
      split
      next hcase =>
        rw [max_eq_right (show a+k-m ≤ s/n*k by linarith [hcase.2.2]),
          min_eq_right (mul_le_mul_of_nonneg_left hcase.1 hdiv.le)]
      next hcase =>
        split
        next hc =>
          rw [max_eq_left (show s/n*k ≤ a+k-m by linarith [hc.2.2.1]), min_eq_right hc.2.2.2]
        next hc =>
          rw [add_comm d a]
          symm; apply min_eq_left
          by_cases hsmall : a+d ≥ k
          · have hlarge : m - (n-s)/n*k ≤ a := le_of_not_ge fun h' =>
              hcase ⟨hsmall, (lt_of_not_ge hdk).le, h'⟩
            exact le_max_of_le_left (le_of_not_ge fun h' => hc ⟨hsmall, (lt_of_not_ge hdk).le, hlarge, h'⟩)
          · exact le_max_of_le_right (mul_le_mul_of_nonneg_left (lt_of_not_ge hsmall).le hdiv.le)

private lemma discreteBound {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (E : Election V C) (S : Finset V) (hs : S.Nonempty)
    (ℓ b : ℕ) (hl : 0 < ℓ) (hc : E.IsBaseCohesive S ℓ)
    (hb : (S.card : ℝ) * (b + (ℓ : ℝ)) ≤ (Fintype.card V : ℝ) * ℓ) :
    let a := (E.commonApproved S).card
    let d := (E.commonDisapproved S).card
    let m := Fintype.card C
    let k := E.k
    ℓ + k ≤ d ∨ (ℓ + b ≤ a + d ∧ (ℓ + m ≤ a + k ∨ ℓ + b ≤ k ∨ ℓ + 2*b ≤ k+d)) := by
  let A := E.commonApproved S
  let D := E.commonDisapproved S
  have hDA : D ⊆ Aᶜ := by
    obtain ⟨i,hi⟩ := hs
    exact fun c h => mem_compl.mpr fun h' => disjoint_left.mp (E.disjoint_AD i)
      ((mem_filter.mp h').2 i hi) ((mem_filter.mp h).2 i hi)
  have hbound (P N : Finset C) (hp : P ⊆ Aᶜ) (hn : N ⊆ A) (hk : P.card ≤ E.k)
      (ht : P.card + N.card ≤ b) :
      ℓ ≤ (D \ P).card + min (A.card - N.card) (E.k - P.card) := by
    have hpA : Disjoint P A := disjoint_left.mpr fun c h => mem_compl.mp (hp h)
    have hf : E.IsFeasibleOutcome (P.disjSum N) := by
      simpa [Election.IsFeasibleOutcome] using And.intro hk (hpA.mono_right hn)
    rcases hc _ hf with ⟨X,hx,hcX,hfX⟩ | h
    · obtain ⟨hxA,hxD⟩ := subset_disjSum.mp hx
      have hr : X.toRight ⊆ D \ P := by
        intro c h
        exact mem_sdiff.mpr ⟨hxD h, fun h' => disjoint_left.mp hfX.2
          (mem_toLeft.mpr (mem_union_left _ (inl_mem_disjSum.mpr h')))
          (mem_toRight.mpr (mem_union_right _ (mem_toRight.mp h)))⟩
      have hleft : X.toLeft ⊆ A \ N := by
        intro c h
        exact mem_sdiff.mpr ⟨hxA h, fun h' => disjoint_left.mp hfX.2
          (mem_toLeft.mpr (mem_union_right _ (mem_toLeft.mp h)))
          (mem_toRight.mpr (mem_union_left _ (inr_mem_disjSum.mpr h')))⟩
      have hcap : P.card + X.toLeft.card ≤ E.k := by
        rw [← card_union_of_disjoint (hpA.mono_right hxA)]
        apply le_trans _ hfX.1
        apply card_le_card
        intro c h
        simpa using h
      have hln := card_le_card hleft
      rw [card_sdiff_of_subset hn] at hln
      rw [← card_toLeft_add_card_toRight] at hcX
      have := card_le_card hr
      omega
    · have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast E.voters_nonempty
      rw [card_disjSum, div_lt_div_iff₀ (by positivity) hn'] at h
      have ht' : (↑(P.card + N.card) : ℝ) ≤ b := by exact_mod_cast ht
      linarith [mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) S.card)]
  let p := min D.card (min b E.k)
  obtain ⟨P,hP,hp⟩ := exists_subset_card_eq (show p ≤ D.card from min_le_left _ _)
  obtain ⟨N,hN,hn⟩ := exists_subset_card_eq (show min A.card (b-p) ≤ A.card from min_le_left _ _)
  have h₁ := hbound P N (hP.trans hDA) hN (by unfold p at *; omega) (by unfold p at *; omega)
  rw [card_sdiff_of_subset hP] at h₁
  let u := min (min b E.k) Aᶜ.card
  have hd := card_le_card hDA
  obtain ⟨U,hpu,hu,hcu⟩ := exists_subsuperset_card_eq (hP.trans hDA)
    (show P.card ≤ u by unfold u p at *; omega) (show u ≤ Aᶜ.card from min_le_right _ _)
  have h₂ := hbound U ∅ hu (empty_subset _ ) (by unfold u at *; omega)
    (by rw [card_empty]; unfold u at *; omega)
  have hdu : (D \ U).card ≤ D.card - P.card := by
    rw [← card_sdiff_of_subset hP]
    exact card_le_card (sdiff_subset_sdiff (Subset.refl _) hpu)
  have ha := A.card_le_univ
  change ℓ + E.k ≤ D.card ∨ (ℓ + b ≤ A.card + D.card ∧
    (ℓ + Fintype.card C ≤ A.card + E.k ∨ ℓ + b ≤ E.k ∨ ℓ + 2*b ≤ E.k+D.card))
  unfold u at hcu
  rw [card_compl] at hcu hd
  unfold p at hp hn
  omega

private lemma feasibleWitness {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (E : Election V C) (S : Finset V) (hs : S.Nonempty)
    (ℓ : ℕ) (T : Finset (C ⊕ C)) (ht : E.IsFeasibleOutcome T)
    (h : let a := (E.commonApproved S).card
         let d := (E.commonDisapproved S).card
         let m := Fintype.card C
         let k := E.k
         let b := T.card
         ℓ + k ≤ d ∨ (ℓ + b ≤ a + d ∧ (ℓ + m ≤ a + k ∨ ℓ + b ≤ k ∨ ℓ + 2*b ≤ k+d))) :
    ∃ X ⊆ (E.commonApproved S).disjSum (E.commonDisapproved S),
      ℓ ≤ X.card ∧ E.IsFeasibleOutcome (T ∪ X) := by
  let A := E.commonApproved S
  let D := E.commonDisapproved S
  let P := T.toLeft \ A
  let N := D \ T.toLeft
  have had : Disjoint A D := by
    obtain ⟨i,hi⟩ := hs
    exact disjoint_left.mpr fun c ha hd => disjoint_left.mp (E.disjoint_AD i)
      ((mem_filter.mp ha).2 i hi) ((mem_filter.mp hd).2 i hi)
  have hP : P.card + (T.toLeft ∩ A).card = T.toLeft.card := card_sdiff_add_card_inter _ _
  have hT := ht.1
  have hfree : T.toLeft ∩ A ⊆ A \ T.toRight := by
    intro c hc
    obtain ⟨hl,ha⟩ := mem_inter.mp hc
    exact mem_sdiff.mpr ⟨ha,disjoint_left.mp ht.2 hl⟩
  obtain ⟨Y, hY, hY', hcy⟩ := exists_subsuperset_card_eq hfree
    (le_min (card_le_card hfree) (show (T.toLeft ∩ A).card ≤ E.k - P.card by omega)) (min_le_left _ _)
  have hYA : Y ⊆ A := hY'.trans sdiff_subset
  have hN : N ⊆ D := sdiff_subset
  refine ⟨Y.disjSum N, disjSum_mono hYA hN, ?_, ?_⟩
  · rw [card_disjSum]
    have hpc : P ⊆ Aᶜ := fun c hc => mem_compl.mpr (mem_sdiff.mp hc).2
    have hpm := card_le_card hpc
    rw [card_compl] at hpm
    have ha := A.card_le_univ
    have hdc : D ∩ T.toLeft ⊆ P := by
      intro c hc
      obtain ⟨hd,hl⟩ := mem_inter.mp hc
      exact mem_sdiff.mpr ⟨hl,disjoint_left.mp had.symm hd⟩
    have hdn := card_le_card hdc
    have hn : N.card + (D ∩ T.toLeft).card = D.card := card_sdiff_add_card_inter _ _
    have hb : T.toLeft.card + T.toRight.card = T.card := card_toLeft_add_card_toRight
    have hda := card_sdiff_add_card_inter A T.toRight
    have hna : (A ∩ T.toRight).card ≤ T.toRight.card := card_le_card inter_subset_right
    change ℓ + E.k ≤ D.card ∨ (ℓ + T.card ≤ A.card + D.card ∧
      (ℓ + Fintype.card C ≤ A.card + E.k ∨ ℓ + T.card ≤ E.k ∨ ℓ + 2*T.card ≤ E.k+D.card)) at h
    omega
  · have he : (T ∪ Y.disjSum N).toLeft = P ∪ Y := by
      ext c
      simp only [mem_toLeft, mem_union, inl_mem_disjSum]
      rw [← mem_toLeft]
      by_cases ha : c ∈ A
      · have hi : c ∈ T.toLeft → c ∈ Y := fun hc => hY (mem_inter.mpr ⟨hc, ha⟩)
        simp only [P, mem_sdiff]; tauto
      · simp [P,ha]
    constructor
    · rw [he]; exact (card_union_le _ _).trans (by omega)
    · apply disjoint_left.mpr
      intro c hc hd
      simp only [mem_toLeft, mem_union, inl_mem_disjSum] at hc
      simp only [mem_toRight, mem_union, inr_mem_disjSum] at hd
      rcases hc with hc | hc <;> rcases hd with hd | hd
      · exact disjoint_left.mp ht.2 (mem_toLeft.mpr hc) (mem_toRight.mpr hd)
      · exact (mem_sdiff.mp hd).2 (mem_toLeft.mpr hc)
      · exact (mem_sdiff.mp (hY' hc)).2 (mem_toRight.mpr hd)
      · exact disjoint_left.mp had (hYA hc) (hN hd)

theorem solution {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (E : Election V C) (S : Finset V) (hSV : S ≠ Finset.univ) :
    (∀ ℓ : ℕ, 0 < ℓ → (ℓ : ℝ) ≤ E.baseClaim S → E.IsBaseCohesive S ℓ) ∧
      (S.Nonempty → ∀ ℓ : ℕ, 0 < ℓ →
        E.baseClaim S + (S.card : ℝ) / ((Fintype.card V : ℝ) - S.card) ≤ ℓ →
          ¬ E.IsBaseCohesive S ℓ) := by
  constructor
  · intro ℓ hℓ hclaim T ht
    by_cases hS : S.Nonempty
    · have hs : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
      have hsn : (S.card : ℝ) < Fintype.card V := by
        exact_mod_cast (show S.card < Fintype.card V by simpa using card_lt_card (ssubset_univ_iff.mpr hSV))
      have hn : (0 : ℝ) < Fintype.card V := by linarith
      have hn' : 0 < 2 * (Fintype.card V : ℝ) - S.card := by linarith
      refine or_iff_not_imp_right.mpr fun hh => feasibleWitness E S hS ℓ T ht ?_
      rw [div_lt_div_iff₀ (by positivity) hn] at hh
      have hr (v : ℕ) (h : (ℓ : ℝ) ≤ (S.card : ℝ) / Fintype.card V * v) : ℓ + T.card ≤ v := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hn] at h
        have h' : (ℓ : ℝ) + T.card ≤ v := by
          apply le_of_mul_le_mul_left _ hs; linarith
        exact_mod_cast h'
      rw [claimForm E S hS hSV] at hclaim
      dsimp only at hclaim ⊢
      rcases le_max_iff.mp hclaim with h | h
      · exact Or.inl (by exact_mod_cast (le_sub_iff_add_le.mp h))
      obtain ⟨h₁,h₂⟩ := le_min_iff.mp h
      refine Or.inr ⟨hr _ (by push_cast; exact h₁), ?_⟩
      rcases le_max_iff.mp h₂ with h | h
      · exact Or.inl (by exact_mod_cast (le_sub_iff_add_le.mp h))
      rcases le_max_iff.mp h with h | h
      · exact Or.inr (.inl (hr _ h))
      right; right
      rw [div_mul_eq_mul_div, le_div_iff₀ hn'] at h
      have h' : (ℓ : ℝ) + 2 * T.card ≤ (E.k : ℝ) + (E.commonDisapproved S).card := by
        apply le_of_mul_le_mul_left _ hs; linarith
      exact_mod_cast h'
    · have he := not_nonempty_iff_eq_empty.mp hS
      subst S
      have hd : E.commonDisapproved ∅ = univ := by ext; simp [Election.commonDisapproved]
      have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast E.voters_nonempty.ne'
      have hk : (E.k : ℝ) ≤ Fintype.card C := by exact_mod_cast E.k_le_card
      have he' : E.baseClaim ∅ = (Fintype.card C : ℝ) - E.k := by
        simp [Election.baseClaim, hd, div_self hn, hk]
      rw [he'] at hclaim
      have hle : ℓ + E.k ≤ Fintype.card C := by exact_mod_cast (le_sub_iff_add_le.mp hclaim)
      left
      refine ⟨(∅ : Finset C).disjSum T.toLeftᶜ, disjSum_mono (empty_subset _) (by rw [hd]; exact subset_univ _), ?_, ?_⟩
      · rw [card_disjSum, card_empty, zero_add, card_compl]; have := ht.1; omega
      · constructor
        · have he : (T ∪ (∅ : Finset C).disjSum T.toLeftᶜ).toLeft = T.toLeft := by ext; simp
          rw [he]; exact ht.1
        · apply disjoint_left.mpr
          intro c hc hr
          simp only [mem_toLeft, mem_union, inl_mem_disjSum, notMem_empty, or_false] at hc
          simp only [mem_toRight, mem_union, inr_mem_disjSum, mem_compl] at hr
          exact hr.elim (fun h => disjoint_left.mp ht.2 (mem_toLeft.mpr hc) (mem_toRight.mpr h))
            (fun h => h (mem_toLeft.mpr hc))
  · intro hS ℓ hℓ hclaim hcoh
    let A := E.commonApproved S
    let D := E.commonDisapproved S
    have hs : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
    have hsn : (S.card : ℝ) < Fintype.card V := by
      exact_mod_cast (show S.card < Fintype.card V by simpa using card_lt_card (ssubset_univ_iff.mpr hSV))
    have hn : (0 : ℝ) < Fintype.card V := by linarith
    have hv : 0 < (Fintype.card V : ℝ) - S.card := by linarith
    let r := ((Fintype.card V : ℝ) - S.card) * ℓ / S.card
    have hr : 0 ≤ r := by unfold r; positivity
    let b := ⌊r⌋₊
    have hb : (S.card : ℝ) * (b + (ℓ : ℝ)) ≤ (Fintype.card V : ℝ) * ℓ := by
      have h : (b : ℝ) ≤ r := Nat.floor_le hr
      unfold r at h
      linarith [(le_div_iff₀ hs).mp h]
    have hf : ((Fintype.card V : ℝ) - S.card) * ℓ < ((b : ℝ) + 1) * S.card :=
      (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one r)
    have hd := discreteBound E S hS ℓ b hℓ hcoh hb
    change ℓ + E.k ≤ D.card ∨ (ℓ + b ≤ A.card + D.card ∧
      (ℓ + Fintype.card C ≤ A.card + E.k ∨ ℓ + b ≤ E.k ∨ ℓ + 2*b ≤ E.k+D.card)) at hd
    have hu := claimForm E S hS hSV
    dsimp only at hu
    rw [hu] at hclaim
    have hgap : 0 < (S.card : ℝ) / ((Fintype.card V : ℝ) - S.card) := div_pos hs hv
    apply not_lt.mpr hclaim
    rcases hd with hl | ⟨h₁,h₂⟩
    · have hl' : (ℓ : ℝ) + E.k ≤ D.card := by exact_mod_cast hl
      exact lt_of_le_of_lt (le_max_of_le_left (le_sub_iff_add_le.mpr hl')) (lt_add_of_pos_right _ hgap)
    have hr (v : ℕ) (h : ℓ + b ≤ v) : (ℓ : ℝ) < (S.card : ℝ) / Fintype.card V * v +
        S.card / ((Fintype.card V : ℝ) - S.card) := by
      have h' : (ℓ : ℝ) + b ≤ v := by exact_mod_cast h
      refine lt_of_lt_of_le (b := (S.card : ℝ) / Fintype.card V * v + S.card / (Fintype.card V : ℝ)) ?_
        (add_le_add le_rfl (div_le_div_of_nonneg_left hs.le hv (by linarith)))
      rw [div_mul_eq_mul_div, ← add_div, lt_div_iff₀ hn]
      linarith [mul_le_mul_of_nonneg_right h' hs.le]
    rw [← max_add_add_right, lt_max_iff]
    right
    rw [← min_add_add_right, lt_min_iff]
    refine ⟨by simpa only [Nat.cast_add] using hr _ h₁, ?_⟩
    rw [← max_add_add_right, lt_max_iff]
    rcases h₂ with h | h | h
    · have h' : (ℓ : ℝ) + Fintype.card C ≤ (A.card : ℝ) + E.k := by exact_mod_cast h
      exact Or.inl (lt_of_le_of_lt (le_sub_iff_add_le.mpr h') (lt_add_of_pos_right _ hgap))
    · right; rw [← max_add_add_right, lt_max_iff]; exact Or.inl (hr _ h)
    · right; rw [← max_add_add_right, lt_max_iff]; right
      have ht : 0 < 2 * (Fintype.card V : ℝ) - S.card := by linarith
      have h' : (ℓ : ℝ) + 2 * b ≤ (E.k : ℝ) + D.card := by exact_mod_cast h
      have hgap' : 2 * (S.card : ℝ) / (2 * (Fintype.card V : ℝ) - S.card) ≤
          S.card / ((Fintype.card V : ℝ) - S.card) := by
        rw [div_le_div_iff₀ ht hv]; nlinarith
      refine lt_of_lt_of_le ?_ (add_le_add le_rfl hgap')
      rw [div_mul_eq_mul_div, ← add_div, lt_div_iff₀ ht]
      change (ℓ : ℝ) * _ < (S.card : ℝ) * ((D.card : ℝ) + E.k) + _
      linarith [mul_le_mul_of_nonneg_right h' hs.le]
