-- Prove2me | solution 1 for PosNegVotes.theorem_2_pav_avgsat
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:22:56.393928+00:00
-- url     : https://prove2.me/submissions/e8d62128-fa84-4b12-ba4c-d4f6ba3b5091

import Mathlib
import Definitions.hex_50.hex_cb.Def_PosNegVotes_PAV

set_option maxHeartbeats 1200000
open PosNegVotes Finset

private lemma Hstep (m : ℕ) : (harmonic (m+1) : ℝ) = (harmonic m : ℝ) + 1 / ((m : ℝ)+1) := by
  rw [harmonic_succ]; push_cast; rw [one_div]

private lemma Hmono : Monotone (fun n => (harmonic n : ℝ)) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [Hstep]; exact le_add_of_nonneg_right (by positivity)

private lemma gain (u v j : ℕ) (hj : j ≤ 2) (hv : u+j ≤ v) :
    (j : ℝ) / (u + 3/2 : ℝ) ≤ (harmonic v : ℝ) - harmonic u := by
  have hh : (harmonic (u+j) : ℝ) ≤ harmonic v := Hmono hv
  apply le_trans _ (sub_le_sub hh le_rfl)
  interval_cases j
  · simp
  · rw [Hstep, add_sub_cancel_left, Nat.cast_one]
    apply one_div_le_one_div_of_le (by positivity); linarith
  · rw [show u+2 = u+1+1 by omega, Hstep, Hstep, Nat.cast_add, Nat.cast_one]
    push_cast; field_simp; nlinarith

private lemma loss (u v a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hs : a+b ≤ u) (hv : u ≤ v+a+b) :
    -((a : ℝ)/u) - (b : ℝ)/u - (a : ℝ)*b / (u*(u-1) : ℝ) ≤ (harmonic v : ℝ) - harmonic u := by
  have hh : (harmonic (u-(a+b)) : ℝ) ≤ harmonic v := Hmono (by omega)
  refine le_trans ?_ (sub_le_sub hh le_rfl)
  interval_cases a <;> interval_cases b
  · simp
  · obtain ⟨t,rfl⟩ : ∃ t, u=t+1 := ⟨u-1,by omega⟩
    simp [Hstep] <;> linarith
  · obtain ⟨t,rfl⟩ : ∃ t, u=t+1 := ⟨u-1,by omega⟩
    simp [Hstep] <;> linarith
  · obtain ⟨t,rfl⟩ : ∃ t, u=t+1+1 := ⟨u-2,by omega⟩
    rw [show t+1+1-(1+1) = t by omega, Hstep, Hstep]
    push_cast; rw [add_sub_cancel_right]; field_simp <;> linarith

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]

private def hit (L : Finset C) (x : C) : ℕ := if x ∈ L then 1 else 0

private lemma hit_le (L : Finset C) (x : C) : hit L x ≤ 1 := by unfold hit; split <;> omega

private lemma hits (L P : Finset C) : (∑ x ∈ P, (hit L x : ℝ)) = (P ∩ L).card := by
  have he : P.filter (· ∈ L) = P ∩ L := by ext; simp
  simp [hit, ← sum_filter, he]

private lemma utilityEq (E : Election V C) (W : Finset C) (i : V) :
    E.utility i W = (W ∩ E.A i).card + (E.D i \ W).card := by
  have he : E.ballotItems i ∩ completeOutcome W = (W ∩ E.A i).disjSum (E.D i \ W) := by
    ext c; cases c <;> simp [Election.ballotItems, completeOutcome, and_comm]
  rw [Election.utility, he, card_disjSum]

private lemma utilInsert (E : Election V C) (W : Finset C) (i : V) (x : C) (hx : x ∉ W) :
    E.utility i (insert x W) + hit (E.D i) x = E.utility i W + hit (E.A i) x := by
  have h (L : Finset C) : (insert x W ∩ L).card = (W ∩ L).card + hit L x := by
    by_cases hh : x ∈ L
    · rw [show insert x W ∩ L = insert x (W ∩ L) by ext; simp; grind,
        card_insert_of_notMem (by simp [hx])]; simp [hit, hh]
    · rw [show insert x W ∩ L = W ∩ L by ext; simp; grind]; simp [hit, hh]
  have h₁ := card_sdiff_add_card_inter (E.D i) W
  have h₂ := card_sdiff_add_card_inter (E.D i) (insert x W)
  rw [inter_comm (E.D i)] at h₁ h₂
  rw [h] at h₂
  rw [utilityEq, utilityEq, h]; omega

private lemma weightedSum (P B : Finset C) (r : ℕ) (hp : P.card ≤ r) (hb : B.card ≤ r)
    (g l : C → V → ℝ) (e : C → C → V → ℝ)
    (hxy : ∀ x ∈ P, ∀ y ∈ B, ∑ i, (g x i + l y i - e x y i) ≤ 0)
    (hx : B.card < r → ∀ x ∈ P, ∑ i, g x i ≤ 0)
    (hy : ∀ y ∈ B, ∑ i, l y i ≤ 0) :
    ∑ i, ((r : ℝ) * ((∑ x ∈ P, g x i) + ∑ y ∈ B, l y i) - ∑ x ∈ P, ∑ y ∈ B, e x y i) ≤ 0 := by
  have h₁ : ∑ i, ∑ x ∈ P, ∑ y ∈ B, (g x i + l y i - e x y i) ≤ 0 := by
    rw [sum_comm]; apply sum_nonpos; intro x h
    rw [sum_comm]; exact sum_nonpos (hxy x h)
  have h₂ : ((r : ℝ)-B.card) * (∑ i, ∑ x ∈ P, g x i) ≤ 0 := by
    rcases hb.eq_or_lt with h | h
    · rw [h, sub_self, zero_mul]
    · rw [sum_comm]; exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (by exact_mod_cast hb)) (sum_nonpos (hx h))
  have h₃ : ((r : ℝ)-P.card) * (∑ i, ∑ y ∈ B, l y i) ≤ 0 := by
    rw [sum_comm]; exact mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (by exact_mod_cast hp)) (sum_nonpos hy)
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h₁ ⊢
  linarith

private noncomputable def addV (E : Election V C) (S : Finset V) (W : Finset C) (x : C) (i : V) : ℝ :=
  if i ∈ S then 1 / ((E.utility i W : ℝ) + 3/2) else -((hit (E.D i) x : ℝ) / E.utility i W)

private noncomputable def dropV (E : Election V C) (S : Finset V) (W : Finset C) (y : C) (i : V) : ℝ :=
  if i ∈ S then ((hit (E.commonDisapproved S) y : ℝ) - hit (E.A i) y) / ((E.utility i W : ℝ) + 3/2)
  else -((hit (E.A i) y : ℝ) / E.utility i W)

private noncomputable def extraV (E : Election V C) (S : Finset V) (W : Finset C) (x y : C) (i : V) : ℝ :=
  if i ∈ S then 0 else (hit (E.D i) x : ℝ) * hit (E.A i) y /
    ((E.utility i W : ℝ) * (E.utility i W - 1 : ℝ))

private lemma optimum (E : Election V C) (W : Finset C) (hW : E.IsPAVOutcome W)
    (Z : Finset C) (hz : Z.card ≤ E.k) (v : V → ℝ)
    (h : ∀ i, v i ≤ (harmonic (E.utility i Z) : ℝ) - harmonic (E.utility i W)) : ∑ i, v i ≤ 0 := by
  apply le_trans (sum_le_sum (s := univ) (fun i _ => h i))
  rw [sum_sub_distrib]; exact sub_nonpos.mpr (hW.2 Z hz)

private lemma swapsBound (E : Election V C) (W : Finset C) (hW : E.IsPAVOutcome W)
    (S : Finset V) (P B : Finset C) (r : ℕ) (hp : P.card ≤ r) (hb : B.card ≤ r)
    (hP : P ⊆ E.commonApproved S \ W) (hB : B ⊆ W) (hgap : B.card < r → W.card < E.k) :
    ∑ i, ((r : ℝ) * ((∑ x ∈ P, addV E S W x i) + ∑ y ∈ B, dropV E S W y i) -
      ∑ x ∈ P, ∑ y ∈ B, extraV E S W x y i) ≤ 0 := by
  have hap (x : C) (hx : x ∈ P) (i : V) (hi : i ∈ S) :
      hit (E.A i) x = 1 ∧ hit (E.D i) x = 0 := by
    have h : x ∈ E.A i := (mem_filter.mp (mem_sdiff.mp (hP hx)).1).2 i hi
    simp [hit, h, disjoint_left.mp (E.disjoint_AD i) h]
  have hdy (y : C) (i : V) (hi : i ∈ S) :
      hit (E.commonDisapproved S) y ≤ hit (E.D i) y ∧
      hit (E.commonDisapproved S) y + hit (E.A i) y ≤ 1 := by
    by_cases h : y ∈ E.commonDisapproved S
    · have h' : y ∈ E.D i := (mem_filter.mp h).2 i hi
      simp [hit,h,h',disjoint_left.mp (E.disjoint_AD i).symm h']
    · simpa [hit,h] using hit_le (E.A i) y
  apply weightedSum P B r hp hb (addV E S W) (dropV E S W) (extraV E S W)
  · intro x hx y hy
    have hxin := (mem_sdiff.mp (hP hx)).2
    have hyin := hB hy
    have hx' : x ∉ W.erase y := fun h => hxin (mem_erase.mp h).2
    apply optimum E W hW (insert x (W.erase y)) (by
      rw [card_insert_of_notMem hx',card_erase_of_mem hyin]
      have := card_pos.mpr (show W.Nonempty from ⟨y,hyin⟩); have := hW.1; omega)
    intro i
    have ho := utilInsert E (W.erase y) i y (notMem_erase _ _)
    rw [insert_erase hyin] at ho
    have hn := utilInsert E (W.erase y) i x hx'
    have h1 := hit_le (E.A i) y
    have h2 := hit_le (E.D i) x
    by_cases hi : i ∈ S
    · obtain ⟨hax,hdx⟩ := hap x hx i hi
      obtain ⟨hdy',hs⟩ := hdy y i hi
      let j := 1 + hit (E.commonDisapproved S) y - hit (E.A i) y
      have he : (j : ℝ) + hit (E.A i) y = 1 + (hit (E.commonDisapproved S) y : ℝ) := by
        exact_mod_cast (show j + hit (E.A i) y = 1 + hit (E.commonDisapproved S) y by unfold j; omega)
      simp only [addV,dropV,extraV,if_pos hi,sub_zero,← add_div]
      rw [show 1 + ((hit (E.commonDisapproved S) y : ℝ) - hit (E.A i) y) = j by linarith]
      exact gain _ _ _ (by unfold j; omega) (by unfold j; omega)
    · have hdx : hit (E.D i) x ≤ (E.D i \ W).card := by
        by_cases h : x ∈ E.D i
        · simp only [hit,if_pos h]; exact card_pos.mpr ⟨x,mem_sdiff.mpr ⟨h,hxin⟩⟩
        · simp [hit,h]
      have hay : hit (E.A i) y ≤ (W ∩ E.A i).card := by
        by_cases h : y ∈ E.A i
        · simp only [hit,if_pos h]; exact card_pos.mpr ⟨y,mem_inter.mpr ⟨hyin,h⟩⟩
        · simp [hit,h]
      simp only [addV,dropV,extraV,if_neg hi,← sub_eq_add_neg]
      exact loss _ _ _ _ h2 h1 (by rw [utilityEq]; omega) (by omega)
  · intro hgap' x hx
    have hxin := (mem_sdiff.mp (hP hx)).2
    apply optimum E W hW (insert x W) (by rw [card_insert_of_notMem hxin]; exact hgap hgap')
    intro i
    have hu := utilInsert E W i x hxin
    by_cases hi : i ∈ S
    · obtain ⟨ha,hd⟩ := hap x hx i hi
      simpa only [addV, if_pos hi, Nat.cast_one] using
        gain (E.utility i W) (E.utility i (insert x W)) 1 (by omega) (by omega)
    · have hl : hit (E.D i) x ≤ (E.D i \ W).card := by
        by_cases h : x ∈ E.D i
        · simp only [hit,if_pos h]; exact card_pos.mpr ⟨x,mem_sdiff.mpr ⟨h,hxin⟩⟩
        · simp [hit,h]
      simpa [addV,hi] using loss (E.utility i W) (E.utility i (insert x W)) _ 0
        (hit_le (E.D i) x) (by omega) (by rw [utilityEq]; omega) (by omega)
  · intro y hy
    by_cases h : y ∈ E.commonDisapproved S
    · have hyin := hB hy
      apply optimum E W hW (W.erase y) ((card_le_card (erase_subset _ _)).trans hW.1)
      intro i
      have hu := utilInsert E (W.erase y) i y (notMem_erase _ _)
      rw [insert_erase hyin] at hu
      by_cases hi : i ∈ S
      · have hd : y ∈ E.D i := (mem_filter.mp h).2 i hi
        have ha := disjoint_left.mp (E.disjoint_AD i).symm hd
        simp [hit,hd,ha] at hu
        simpa [dropV,hi,hit,h,ha] using gain (E.utility i W) (E.utility i (W.erase y)) 1 (by omega) (by omega)
      · have hl : hit (E.A i) y ≤ (W ∩ E.A i).card := by
          by_cases ha : y ∈ E.A i
          · simp only [hit,if_pos ha]; exact card_pos.mpr ⟨y,mem_inter.mpr ⟨hyin,ha⟩⟩
          · simp [hit,ha]
        simpa [dropV,hi] using loss (E.utility i W) (E.utility i (W.erase y)) 0 _
          (by omega) (hit_le (E.A i) y) (by rw [utilityEq]; omega) (by omega)
    · apply sum_nonpos
      intro i _
      unfold dropV; split
      · rw [show hit (E.commonDisapproved S) y = 0 by simp [hit,h], Nat.cast_zero]
        exact div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
      · exact neg_nonpos.mpr (by positivity)

private lemma crossCost (u a b : ℕ) (h : a+b ≤ u) :
    (a : ℝ) * b / ((u : ℝ) * (u-1 : ℝ)) < 1 := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have hua : (a : ℝ) < u := by exact_mod_cast (show a < u by omega)
  have hub : (b : ℝ) + 1 ≤ u := by exact_mod_cast (show b + 1 ≤ u by omega)
  have hbp : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hup : (0 : ℝ) < u := by linarith
  rw [div_lt_one (mul_pos hup (by linarith : (0 : ℝ) < u-1))]
  exact (mul_lt_mul_of_pos_right hua hbp).trans_le (mul_le_mul_of_nonneg_left (by linarith) hup.le)

private lemma outside (E : Election V C) (W P B : Finset C) (S : Finset V) (r : ℕ)
    (hp : ∀ x ∈ P, x ∉ W) (hb : B ⊆ W) (i : V) (hi : i ∉ S) :
    -((r : ℝ)+1) ≤ (r : ℝ) * ((∑ x ∈ P, addV E S W x i) + ∑ y ∈ B, dropV E S W y i) -
      ∑ x ∈ P, ∑ y ∈ B, extraV E S W x y i := by
  have hc : (P ∩ E.D i).card + (B ∩ E.A i).card ≤ E.utility i W := by
    rw [utilityEq,add_comm]
    apply Nat.add_le_add
    · exact card_le_card (inter_subset_inter hb (Subset.refl _))
    · apply card_le_card; intro x hx
      exact mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hp x (mem_inter.mp hx).1⟩
  have hl : ((↑(P ∩ E.D i).card : ℝ) + (B ∩ E.A i).card) / E.utility i W ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hc) (by positivity)
  have he := crossCost _ _ _ hc
  simp only [addV, dropV, extraV, if_neg hi, sum_neg_distrib, ← sum_div, ← mul_sum, ← sum_mul, hits]
  rw [add_div] at hl
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) r)]

private lemma inside (E : Election V C) (W P : Finset C) (S : Finset V) (r q a : ℕ)
    (B : Finset C) (hB : B = W \ E.commonApproved S)
    (ha : a = (W ∩ E.commonApproved S).card) (hq : q = a+P.card+(E.commonDisapproved S).card)
    (i : V) (hi : i ∈ S) :
    a ≤ E.utility i W ∧ q ≤ E.utility i W + P.card + B.card ∧
    (r : ℝ) * ((q : ℝ) - E.utility i W) / ((E.utility i W : ℝ) + 3/2) ≤
      (r : ℝ) * ((∑ x ∈ P, addV E S W x i) + ∑ y ∈ B, dropV E S W y i) -
        ∑ x ∈ P, ∑ y ∈ B, extraV E S W x y i := by
  let A := E.commonApproved S
  let D := E.commonDisapproved S
  have hA : A ⊆ E.A i := fun _ h => (mem_filter.mp h).2 i hi
  have hD : D ⊆ E.D i := fun _ h => (mem_filter.mp h).2 i hi
  have hsum : a + (B ∩ E.A i).card ≤ (W ∩ E.A i).card := by
    rw [ha,← card_union_of_disjoint (show Disjoint (W ∩ A) (B ∩ E.A i) from disjoint_left.mpr
      fun c hc hc' => (mem_sdiff.mp (hB ▸ (mem_inter.mp hc').1)).2 (mem_inter.mp hc).2)]
    apply card_le_card
    exact union_subset (inter_subset_inter (Subset.refl _) hA)
      (inter_subset_inter (by rw [hB]; exact sdiff_subset) (Subset.refl _))
  have hdis : (D \ W).card ≤ (E.D i \ W).card := card_le_card (sdiff_subset_sdiff hD (Subset.refl _))
  have hbw : D ∩ W ⊆ B ∩ D := by
    intro c hc
    obtain ⟨hd,hw⟩ := mem_inter.mp hc
    rw [hB]; exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hw, fun h => disjoint_left.mp (E.disjoint_AD i) (hA h) (hD hd)⟩,hd⟩
  have hcd := card_le_card hbw
  have hsd := card_sdiff_add_card_inter D W
  have hcb : (B ∩ D).card ≤ B.card := card_le_card inter_subset_left
  have hu := utilityEq E W i
  change q = a+P.card+D.card at hq
  refine ⟨by omega,by omega,?_⟩
  have hq' : (q : ℝ) + (B ∩ E.A i).card ≤ (E.utility i W : ℝ) + P.card + (B ∩ D).card := by
    exact_mod_cast (show q + (B ∩ E.A i).card ≤ E.utility i W + P.card + (B ∩ D).card by omega)
  simp only [addV,dropV,extraV,if_pos hi,sum_const_zero,sub_zero,sum_const,nsmul_eq_mul,
    ← sum_div,sum_sub_distrib,hits]
  rw [← mul_div_assoc,mul_one,← add_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change _ ≤ _ + ((↑(B ∩ D).card : ℝ) - _)
  linarith

private lemma finalBound (s n k r q U : ℝ) (hs : 0 < s) (hn : s ≤ n) (hk : 0 ≤ k)
    (hr : 0 ≤ r) (hu : 0 ≤ U) (hlo : k ≤ U+r) (hhi : q ≤ U+2*r)
    (h : r*s*(q-U) ≤ (r+1)*(n-s)*(U+3/2)) :
    (1 - 2/(k+4)) * (s/n*q) - 3/2 ≤ U := by
  have hn' := hs.trans_le hn
  have hk' : 0 < k+2 := by linarith
  have hk'' : 0 < k+4 := by linarith
  have hu' : 0 < U+3/2 := by linarith
  by_contra! bad
  have hback : n*(U+3/2)*(k+4) < (k+2)*(s*q) := by
    field_simp at bad; linarith
  have hsq : n*(U+3/2) < s*q := by
    apply lt_of_mul_lt_mul_left _ hk'.le
    linarith [mul_pos hn' hu']
  have hsq' := hsq.trans_le (mul_le_mul_of_nonneg_left hhi hs.le)
  have hr' : 0 < r := by
    by_contra! h'; have : r = 0 := by linarith
    rw [this] at hsq'; nlinarith
  have hnrat : (n-s)*(k+r) < n*(2*r-3/2) := by
    linarith [mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hn)]
  have hnrat' : (n-s)*(k+2) ≤ 2*n*r := by
    apply le_of_mul_le_mul_right _ (show 0 < k+r by positivity)
    have aux : (2*r-3/2)*(k+2) ≤ 2*r*(k+r) := by nlinarith [sq_nonneg (r-1)]
    linarith [mul_lt_mul_of_pos_right hnrat hk',mul_le_mul_of_nonneg_left aux hn'.le]
  linarith only [mul_lt_mul_of_pos_left hback hr',mul_le_mul_of_nonneg_right hnrat' hu'.le,
    mul_le_mul_of_nonneg_right h hk'.le, mul_nonneg (mul_nonneg hr hs.le) hk'.le]

private lemma averageBound (S : Finset V) (u : V → ℕ) (r q : ℕ) (U : ℝ)
    (hU : 0 ≤ U) (he : (∑ i ∈ S, (u i : ℝ)) = S.card * U) :
    (r : ℝ)*S.card*((q : ℝ)-U) ≤ (∑ i ∈ S, (r : ℝ)*((q : ℝ)-u i)/(u i + 3/2 : ℝ)) * (U+3/2) := by
  have hsq (i : V) : (r : ℝ)*((q : ℝ)-U)*(U+3/2) + (r : ℝ)*(q+3/2)*(U-u i) ≤
      ((r : ℝ)*((q : ℝ)-u i)/(u i + 3/2 : ℝ)) * (U+3/2) * (U+3/2) := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [mul_nonneg (show 0 ≤ (r : ℝ)*(q+3/2) by positivity) (sq_nonneg (U-u i))]
  have h := sum_le_sum (s := S) (fun i _ => hsq i)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,he,
    sub_self,mul_zero,add_zero,← sum_mul,← sum_mul] at h
  apply le_of_mul_le_mul_right _ (show 0 < U+3/2 by linarith)
  linarith only [h]

theorem solution {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (E : Election V C) (W : Finset C) (hW : E.IsPAVOutcome W)
    (S : Finset V) (ℓ : ℝ) (hS : E.IsCohesive S ℓ) :
    (1 - 2 / ((E.k : ℝ) + 4)) * ℓ - 3 / 2 ≤ E.avgsat S W := by
  let A := E.commonApproved S
  let D := E.commonDisapproved S
  let q := min E.k A.card + D.card
  have hq : ℓ ≤ (S.card : ℝ) / Fintype.card V * q := by
    unfold q; rw [Nat.cast_add,add_comm (↑(min E.k A.card) : ℝ)]; exact hS
  have hcoef : 0 ≤ 1 - 2/((E.k : ℝ)+4) := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) E.k]) (by positivity))
  apply le_trans (sub_le_sub (mul_le_mul_of_nonneg_left hq hcoef) le_rfl)
  by_cases hne : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hne]; simp [Election.avgsat]; norm_num
  let a := (W ∩ A).card
  let B := W \ A
  let r := E.k-a
  have hw := hW.1
  have he : B.card + a = W.card := card_sdiff_add_card_inter _ _
  have he' : (A \ W).card + a = A.card := by unfold a; rw [inter_comm]; exact card_sdiff_add_card_inter _ _
  have ha : a + r = E.k := by unfold r; omega
  obtain ⟨P,hP,hp⟩ := exists_subset_card_eq (s := A \ W) (n := min E.k A.card - a) (by omega)
  have hq' : q = a + P.card + D.card := by unfold q; omega
  have hp' : P.card ≤ r := by omega
  have hb : B.card ≤ r := by omega
  have hB : B ⊆ W := sdiff_subset
  have hsw := swapsBound E W hW S P B r hp' hb hP hB (by omega)
  let u := fun i => E.utility i W
  let U := E.avgsat S W
  have hs : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hne
  have hU : 0 ≤ U := by unfold U Election.avgsat; positivity
  have hsum : (∑ i ∈ S, (u i : ℝ)) = S.card * U := by
    unfold U Election.avgsat u; field_simp
  have hi := inside E W P S r q a B rfl rfl hq'
  have hlo : (E.k : ℝ) ≤ U+r := by
    have hl : (∑ _i ∈ S, (a : ℝ)) ≤ ∑ i ∈ S, (u i : ℝ) := sum_le_sum (fun i h => by
      exact_mod_cast (hi i h).1)
    rw [sum_const,nsmul_eq_mul,hsum] at hl
    have ha' : (a : ℝ) + r = E.k := by exact_mod_cast ha
    linarith [le_of_mul_le_mul_left hl hs]
  have hhi : (q : ℝ) ≤ U+2*r := by
    have hl : (∑ _i ∈ S, (q : ℝ)) ≤ ∑ i ∈ S, ((u i : ℝ) + 2*r) := sum_le_sum (fun i h => by
      have hi' : q ≤ u i + P.card + B.card := (hi i h).2.1
      exact_mod_cast (show q ≤ u i + 2*r by omega))
    rw [sum_add_distrib,hsum,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hl
    apply le_of_mul_le_mul_left _ hs; linarith
  apply finalBound S.card (Fintype.card V) E.k r q U hs (by exact_mod_cast S.card_le_univ)
    (by positivity) (by positivity) hU hlo hhi
  apply le_trans (averageBound S u r q U hU hsum)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← sum_add_sum_compl S] at hsw
  have hv := add_le_add (sum_le_sum (s := S) (fun i h => (hi i h).2.2))
    (sum_le_sum (s := Sᶜ) (fun i h => outside E W P B S r (fun x hx => (mem_sdiff.mp (hP hx)).2) hB i (mem_compl.mp h)))
  have hfin := hv.trans hsw
  rw [sum_const,nsmul_eq_mul,card_compl,Nat.cast_sub S.card_le_univ] at hfin
  unfold u; linarith only [hfin]
