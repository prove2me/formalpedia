-- Prove2me | solution 1 for GivenDegreeSeq.GraphLimit.claim_6_3
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-07T01:17:17.904634+00:00
-- url     : https://prove2.me/submissions/e0ee8648-3592-4857-bb26-34be9655091e

import Mathlib

open scoped BigOperators
namespace ContingencyRounding

theorem integral_of_not_fractional {x : ℝ} (hb : 0 ≤ x ∧ x ≤ 1)
    (h : ¬ (0 < x ∧ x < 1)) : x = 0 ∨ x = 1 := by
  by_contra hn
  push Not at hn
  exact h ⟨lt_of_le_of_ne hb.1 hn.1.symm, lt_of_le_of_ne hb.2 hn.2⟩

/-- An integer-sum unit-box vector cannot have exactly one fractional coordinate. -/
theorem exists_other_fractional {A : Type} [Fintype A] (f : A → ℝ)
    (hb : ∀ a, 0 ≤ f a ∧ f a ≤ 1) (k : ℤ)
    (hs : ∑ a, f a = (k : ℝ)) (a : A) (ha : 0 < f a ∧ f a < 1) :
    ∃ b : A, b ≠ a ∧ 0 < f b ∧ f b < 1 := by
  classical
  by_contra h
  let z : A → ℤ := fun b => if f b = 1 then 1 else 0
  have he : ∀ b ∈ Finset.univ.erase a, f b = (z b : ℝ) := by
    intro b hb'
    have hba := Finset.ne_of_mem_erase hb'
    have hn : ¬ (0 < f b ∧ f b < 1) := fun hf => h ⟨b, hba, hf⟩
    rcases integral_of_not_fractional (hb b) hn with h0 | h1
    · simp [z, h0]
    · simp [z, h1]
  have hsum : (∑ b ∈ Finset.univ.erase a, f b) =
      ((∑ b ∈ Finset.univ.erase a, z b : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl he
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), hsum] at hs
  let d : ℤ := k - ∑ b ∈ Finset.univ.erase a, z b
  have hd : f a = (d : ℝ) := by dsimp [d]; rw [Int.cast_sub]; linarith
  have hpos : (0 : ℤ) < d := by exact_mod_cast (show (0 : ℝ) < (d : ℝ) by rw [← hd]; exact ha.1)
  have hlt : d < (1 : ℤ) := by exact_mod_cast (show (d : ℝ) < 1 by rw [← hd]; exact ha.2)
  omega

noncomputable def fractional {I J : Type} [Fintype I] [Fintype J] (u : I → J → ℝ) :
    Finset (I × J) := by
  classical
  exact Finset.univ.filter (fun ij => 0 < u ij.1 ij.2 ∧ u ij.1 ij.2 < 1)

@[simp] theorem mem_fractional {I J : Type} [Fintype I] [Fintype J] (u : I → J → ℝ)
    (i : I) (j : J) : (i,j) ∈ fractional u ↔ 0 < u i j ∧ u i j < 1 := by
  classical
  simp [fractional]

/-- Every incident row and column has at least two fractional entries.
Counting edges twice gives at least as many edges as active vertices. -/
theorem fractional_card_ge_active {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (u : I → J → ℝ) (r : I → ℤ) (c : J → ℤ)
    (hb : ∀ i j, 0 ≤ u i j ∧ u i j ≤ 1)
    (hr : ∀ i, ∑ j, u i j = (r i : ℝ)) (hc : ∀ j, ∑ i, u i j = (c j : ℝ)) :
    let E := fractional u
    let R := E.image Prod.fst
    let C := E.image Prod.snd
    R.card + C.card ≤ E.card := by
  classical
  dsimp only
  let E := fractional u
  let R := E.image Prod.fst
  let C := E.image Prod.snd
  change R.card + C.card ≤ E.card
  have hrow : ∀ i ∈ R, 2 ≤ (E.filter (fun e => e.1 = i)).card := by
    intro i hi
    obtain ⟨⟨i', j⟩, he, hie⟩ := Finset.mem_image.mp hi
    dsimp at hie
    subst i'
    have hf := (mem_fractional u i j).mp he
    obtain ⟨j', hj', hfrac⟩ := exists_other_fractional (u i) (hb i) (r i) (hr i) j hf
    have he' : (i,j') ∈ E := (mem_fractional u i j').mpr hfrac
    apply Nat.succ_le_of_lt
    apply Finset.one_lt_card.mpr
    exact ⟨(i,j), Finset.mem_filter.mpr ⟨he,rfl⟩, (i,j'),
      Finset.mem_filter.mpr ⟨he',rfl⟩, by simpa using hj'.symm⟩
  have hcol : ∀ j ∈ C, 2 ≤ (E.filter (fun e => e.2 = j)).card := by
    intro j hj
    obtain ⟨⟨i, j'⟩, he, hje⟩ := Finset.mem_image.mp hj
    dsimp at hje
    subst j'
    have hf := (mem_fractional u i j).mp he
    obtain ⟨i', hi', hfrac⟩ := exists_other_fractional (fun x => u x j)
      (fun x => hb x j) (c j) (hc j) i hf
    have he' : (i',j) ∈ E := (mem_fractional u i' j).mpr hfrac
    apply Nat.succ_le_of_lt
    apply Finset.one_lt_card.mpr
    exact ⟨(i,j), Finset.mem_filter.mpr ⟨he,rfl⟩, (i',j),
      Finset.mem_filter.mpr ⟨he',rfl⟩, by simpa using hi'.symm⟩
  have hR : 2 * R.card ≤ E.card := calc
    _ = ∑ _i ∈ R, 2 := by simp [mul_comm]
    _ ≤ ∑ i ∈ R, (E.filter (fun e => e.1 = i)).card := Finset.sum_le_sum hrow
    _ = _ := (Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
      (fun e he => Finset.mem_image_of_mem _ he)).symm
  have hC : 2 * C.card ≤ E.card := calc
    _ = ∑ _j ∈ C, 2 := by simp [mul_comm]
    _ ≤ ∑ j ∈ C, (E.filter (fun e => e.2 = j)).card := Finset.sum_le_sum hcol
    _ = _ := (Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
      (fun e he => Finset.mem_image_of_mem _ he)).symm
  omega


/-- Extend a vector indexed by a finite set of matrix entries by zero. -/
noncomputable def extend {I J : Type} (E : Finset (I × J)) (x : ↥E → ℝ)
    (i : I) (j : J) : ℝ := by
  classical
  exact if h : (i,j) ∈ E then x ⟨(i,j),h⟩ else 0

theorem extend_add {I J : Type} (E : Finset (I × J)) (x y : ↥E → ℝ) (i : I) (j : J) :
    extend E (x+y) i j = extend E x i j + extend E y i j := by
  classical
  by_cases h : (i,j) ∈ E <;> simp [extend, h]

theorem extend_smul {I J : Type} (E : Finset (I × J)) (k : ℝ) (x : ↥E → ℝ)
    (i : I) (j : J) :
    extend E (k • x) i j = k * extend E x i j := by
  classical
  by_cases h : (i,j) ∈ E <;> simp [extend, h, smul_eq_mul]

/-- Linear map measuring selected row and column sums of an edge direction. -/
noncomputable def marginMap {I J : Type} [Fintype I] [Fintype J]
    (E : Finset (I × J)) (R : Finset I) (C : Finset J) :
    (↥E → ℝ) →ₗ[ℝ] (↥R ⊕ ↥C → ℝ) where
  toFun x v := match v with
    | .inl i => ∑ j : J, extend E x i.val j
    | .inr j => ∑ i : I, extend E x i j.val
  map_add' := by
    intro x y
    funext v
    cases v <;> simp [extend_add, Finset.sum_add_distrib]
  map_smul' := by
    intro k x
    funext v
    cases v <;> simp [extend_smul, Finset.mul_sum, smul_eq_mul]

/-- A nonempty fractional edge set has a nonzero margin-preserving direction
supported on it. Instead of extracting an even cycle, use rank-nullity on the
active row/column constraints, omitting one redundant row. -/
theorem exists_balanced_direction {I J : Type} [Fintype I] [Fintype J]
    (u : I → J → ℝ) (r : I → ℤ) (c : J → ℤ)
    (hb : ∀ i j, 0 ≤ u i j ∧ u i j ≤ 1)
    (hr : ∀ i, ∑ j, u i j = (r i : ℝ)) (hc : ∀ j, ∑ i, u i j = (c j : ℝ))
    (hne : (fractional u).Nonempty) :
    ∃ d : I → J → ℝ, (∃ i j, d i j ≠ 0) ∧
      (∀ i j, (i,j) ∉ fractional u → d i j = 0) ∧
      (∀ i, ∑ j, d i j = 0) ∧ (∀ j, ∑ i, d i j = 0) := by
  classical
  let E := fractional u
  let R := E.image Prod.fst
  let C := E.image Prod.snd
  have hcount : R.card + C.card ≤ E.card := fractional_card_ge_active u r c hb hr hc
  obtain ⟨⟨i0,j0⟩, he0⟩ := hne
  have hi0 : i0 ∈ R := Finset.mem_image_of_mem Prod.fst he0
  let R0 := R.erase i0
  let L := marginMap E R0 C
  have hpos : 0 < R.card := Finset.card_pos.mpr ⟨i0,hi0⟩
  have hdim : Fintype.card (↥R0 ⊕ ↥C) < Fintype.card ↥E := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe]
    dsimp [R0]
    rw [Finset.card_erase_of_mem hi0]
    omega
  have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simpa only [Module.finrank_fintype_fun_eq_card] using hdim)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hxzero : L x = 0 := LinearMap.mem_ker.mp hx
  let d := extend E x
  have hd_support : ∀ i j, (i,j) ∉ E → d i j = 0 := by
    intro i j h
    simp [d, extend, h]
  have hd_nonzero : ∃ i j, d i j ≠ 0 := by
    by_contra hn
    apply hx0
    funext e
    obtain ⟨⟨i,j⟩, he⟩ := e
    have hzero : d i j = 0 := by
      by_contra h
      exact hn ⟨i,j,h⟩
    simpa [d, extend, he] using hzero
  have hrow' : ∀ i, i ≠ i0 → ∑ j, d i j = 0 := by
    intro i hi
    by_cases hR : i ∈ R
    · have hR0 : i ∈ R0 := Finset.mem_erase.mpr ⟨hi,hR⟩
      exact congrFun hxzero (Sum.inl ⟨i,hR0⟩)
    · apply Finset.sum_eq_zero
      intro j _
      exact hd_support i j (fun h => hR (Finset.mem_image_of_mem Prod.fst h))
  have hcol : ∀ j, ∑ i, d i j = 0 := by
    intro j
    by_cases hC : j ∈ C
    · exact congrFun hxzero (Sum.inr ⟨j,hC⟩)
    · apply Finset.sum_eq_zero
      intro i _
      exact hd_support i j (fun h => hC (Finset.mem_image_of_mem Prod.snd h))
  have htotal : (∑ i, ∑ j, d i j) = 0 := by
    rw [Finset.sum_comm]
    simp [hcol]
  have hsingle : (∑ i, ∑ j, d i j) = ∑ j, d i0 j := by
    apply Finset.sum_eq_single i0
    · intro i _ hi
      exact hrow' i hi
    · simp
  have hrow : ∀ i, ∑ j, d i j = 0 := by
    intro i
    by_cases hi : i = i0
    · subst i
      exact hsingle.symm.trans htotal
    · exact hrow' i hi
  exact ⟨d,hd_nonzero,hd_support,hrow,hcol⟩


/-- Move along any nonzero supported balanced direction to the first boundary. -/
theorem perturb_to_boundary {I J : Type} [Fintype I] [Fintype J]
    (u d : I → J → ℝ)
    (hb : ∀ i j, 0 ≤ u i j ∧ u i j ≤ 1)
    (hd : ∃ i j, d i j ≠ 0)
    (hs : ∀ i j, (i,j) ∉ fractional u → d i j = 0)
    (hr : ∀ i, ∑ j, d i j = 0) (hc : ∀ j, ∑ i, d i j = 0) :
    ∃ v : I → J → ℝ, (∀ i j, 0 ≤ v i j ∧ v i j ≤ 1) ∧
      (∀ i, ∑ j, v i j = ∑ j, u i j) ∧
      (∀ j, ∑ i, v i j = ∑ i, u i j) ∧
      (fractional v).card < (fractional u).card := by
  classical
  let S : Finset (I × J) := Finset.univ.filter (fun e => d e.1 e.2 ≠ 0)
  let slack (e : I × J) : ℝ :=
    if 0 < d e.1 e.2 then (1 - u e.1 e.2) / d e.1 e.2
    else u e.1 e.2 / (-d e.1 e.2)
  have hS : S.Nonempty := by
    obtain ⟨i,j,h⟩ := hd
    exact ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have hfrac : ∀ i j, d i j ≠ 0 → 0 < u i j ∧ u i j < 1 := by
    intro i j h
    apply (mem_fractional u i j).mp
    by_contra hn
    exact h (hs i j hn)
  have hslack : ∀ e ∈ S, 0 < slack e := by
    rintro ⟨i,j⟩ he
    have hne := (Finset.mem_filter.mp he).2
    have hf := hfrac i j hne
    dsimp [slack]
    split
    · rename_i hpos
      exact div_pos (sub_pos.mpr hf.2) hpos
    · rename_i hnot
      have hneg : d i j < 0 := lt_of_le_of_ne (le_of_not_gt hnot) hne
      exact div_pos hf.1 (neg_pos.mpr hneg)
  obtain ⟨⟨i0,j0⟩,he0,hmin⟩ := Finset.exists_min_image S slack hS
  let t := slack (i0,j0)
  have ht : 0 < t := hslack _ he0
  have ht_le : ∀ i j, d i j ≠ 0 → t ≤ slack (i,j) := by
    intro i j h
    exact hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  let v (i : I) (j : J) := u i j + t * d i j
  have hv : ∀ i j, 0 ≤ v i j ∧ v i j ≤ 1 := by
    intro i j
    have hbox := hb i j
    rcases lt_trichotomy (d i j) 0 with hneg | heq | hpos
    · have hle := ht_le i j (ne_of_lt hneg)
      simp only [slack, if_neg (not_lt_of_ge hneg.le)] at hle
      have hmul := (le_div_iff₀ (neg_pos.mpr hneg)).mp hle
      have hsign := mul_nonpos_of_nonneg_of_nonpos ht.le hneg.le
      dsimp [v]
      constructor <;> linarith
    · simpa [v, heq] using hbox
    · have hle := ht_le i j (ne_of_gt hpos)
      simp only [slack, if_pos hpos] at hle
      have hmul := (le_div_iff₀ hpos).mp hle
      have hsign := mul_nonneg ht.le hpos.le
      dsimp [v]
      constructor <;> linarith
  have hv_eq : v i0 j0 = 0 ∨ v i0 j0 = 1 := by
    have hne := (Finset.mem_filter.mp he0).2
    by_cases hpos : 0 < d i0 j0
    · right
      dsimp [v, t, slack]
      rw [if_pos hpos, div_mul_cancel₀ _ (ne_of_gt hpos)]
      ring
    · left
      dsimp [v, t, slack]
      rw [if_neg hpos]
      have hneg : -d i0 j0 ≠ 0 := neg_ne_zero.mpr hne
      have hmul := div_mul_cancel₀ (u i0 j0) hneg
      linarith
  have hsubset : fractional v ⊆ fractional u := by
    rintro ⟨i,j⟩ hmem
    by_contra hn
    have hzero := hs i j hn
    have heq : v i j = u i j := by simp [v,hzero]
    apply hn
    rw [mem_fractional] at hmem ⊢
    rwa [heq] at hmem
  have he_old : (i0,j0) ∈ fractional u :=
    (mem_fractional u _ _).mpr (hfrac _ _ (Finset.mem_filter.mp he0).2)
  have he_new : (i0,j0) ∉ fractional v := by
    rw [mem_fractional]
    rcases hv_eq with hh | hh <;> simp [hh]
  have hlt : (fractional v).card < (fractional u).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, ?_⟩
    intro heq
    exact he_new (heq ▸ he_old)
  refine ⟨v,hv,?_,?_,hlt⟩
  · intro i
    simp [v, Finset.sum_add_distrib, ← Finset.mul_sum, hr]
  · intro j
    simp [v, Finset.sum_add_distrib, ← Finset.mul_sum, hc]

theorem fractional_reduction {I J : Type} [Fintype I] [Fintype J]
    (u : I → J → ℝ) (r : I → ℤ) (c : J → ℤ)
    (hb : ∀ i j, 0 ≤ u i j ∧ u i j ≤ 1)
    (hr : ∀ i, ∑ j, u i j = (r i : ℝ)) (hc : ∀ j, ∑ i, u i j = (c j : ℝ))
    (hne : (fractional u).Nonempty) :
    ∃ v : I → J → ℝ, (∀ i j, 0 ≤ v i j ∧ v i j ≤ 1) ∧
      (∀ i, ∑ j, v i j = (r i : ℝ)) ∧ (∀ j, ∑ i, v i j = (c j : ℝ)) ∧
      (fractional v).card < (fractional u).card := by
  obtain ⟨d,hd,hs,hdr,hdc⟩ := exists_balanced_direction u r c hb hr hc hne
  obtain ⟨v,hv,hvr,hvc,hlt⟩ := perturb_to_boundary u d hb hd hs hdr hdc
  exact ⟨v,hv,fun i => (hvr i).trans (hr i),fun j => (hvc j).trans (hc j),hlt⟩

/-- Every finite feasible real unit-box matrix with integer margins has a
zero-one natural-number matrix with the same margins. -/
theorem unit_rounding {I J : Type} [Fintype I] [Fintype J]
    (u : I → J → ℝ) (r : I → ℤ) (c : J → ℤ)
    (hb : ∀ i j, 0 ≤ u i j ∧ u i j ≤ 1)
    (hr : ∀ i, ∑ j, u i j = (r i : ℝ)) (hc : ∀ j, ∑ i, u i j = (c j : ℝ)) :
    ∃ M : Matrix I J ℕ, (∀ i j, M i j ≤ 1) ∧
      (∀ i, ((∑ j, M i j : ℕ) : ℤ) = r i) ∧
      (∀ j, ((∑ i, M i j : ℕ) : ℤ) = c j) := by
  classical
  let P (k : ℕ) : Prop := ∀ u : I → J → ℝ, (fractional u).card = k →
      (∀ i j, 0 ≤ u i j ∧ u i j ≤ 1) →
      (∀ i, ∑ j, u i j = (r i : ℝ)) → (∀ j, ∑ i, u i j = (c j : ℝ)) →
      ∃ M : Matrix I J ℕ, (∀ i j, M i j ≤ 1) ∧
        (∀ i, ((∑ j, M i j : ℕ) : ℤ) = r i) ∧
        (∀ j, ((∑ i, M i j : ℕ) : ℤ) = c j)
  have main : ∀ k, P k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro q hk hqb hqr hqc
      by_cases hne : (fractional q).Nonempty
      · obtain ⟨v,hvb,hvr,hvc,hlt⟩ := fractional_reduction q r c hqb hqr hqc hne
        exact ih (fractional v).card (hlt.trans_le hk.le) v rfl hvb hvr hvc
      · let M : Matrix I J ℕ := fun i j => if q i j = 1 then 1 else 0
        have hentry : ∀ i j, (M i j : ℝ) = q i j := by
          intro i j
          have hnot : ¬ (0 < q i j ∧ q i j < 1) := by
            intro hfrac
            exact hne ⟨(i,j),(mem_fractional q i j).mpr hfrac⟩
          rcases integral_of_not_fractional (hqb i j) hnot with h0 | h1
          · simp [M,h0]
          · simp [M,h1]
        refine ⟨M, ?_, ?_, ?_⟩
        · intro i j
          simp only [M]
          split <;> omega
        · intro i
          apply Int.cast_injective (α := ℝ)
          push_cast
          simpa only [hentry] using hqr i
        · intro j
          apply Int.cast_injective (α := ℝ)
          push_cast
          simpa only [hentry] using hqc j
  exact main (fractional u).card u rfl hb hr hc


end ContingencyRounding


namespace GivenDegreeSeq.GraphLimit

open scoped BigOperators

/-- Move a bounded strictly fractional matrix to exact prescribed margins.
The correction is at most three times the per-coordinate tolerance. -/
theorem real_margins_of_close_margins
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (δ ε : ℝ)
    (hε : 0 ≤ ε) (hδε : 3*ε ≤ δ)
    (p : Fin m → Fin n → ℝ) (hp : ∀ i j, δ ≤ p i j ∧ p i j ≤ 1-δ)
    (r : Fin m → ℝ) (c : Fin n → ℝ) (hs : ∑ i, r i = ∑ j, c j)
    (hr : ∀ i, |r i - ∑ j, p i j| ≤ ε*n)
    (hc : ∀ j, |c j - ∑ i, p i j| ≤ ε*m) :
    ∃ q : Fin m → Fin n → ℝ,
      (∀ i j, 0 ≤ q i j ∧ q i j ≤ 1) ∧
      (∀ i, ∑ j, q i j = r i) ∧ (∀ j, ∑ i, q i j = c j) := by
  let a (i : Fin m) := (r i - ∑ j, p i j)/(n : ℝ)
  let b (j : Fin n) := (c j - ∑ i, p i j)/(m : ℝ)
  let d := (∑ i, a i)/(m : ℝ)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha (i : Fin m) : |a i| ≤ ε := by
    dsimp [a]
    rw [abs_div, abs_of_pos hn']
    exact (div_le_iff₀ hn').mpr (hr i)
  have hb (j : Fin n) : |b j| ≤ ε := by
    dsimp [b]
    rw [abs_div, abs_of_pos hm']
    exact (div_le_iff₀ hm').mpr (hc j)
  have hd : |d| ≤ ε := by
    dsimp [d]
    rw [abs_div, abs_of_pos hm']
    apply (div_le_iff₀ hm').2
    exact (Finset.abs_sum_le_sum_abs _ _).trans (by
      calc
        _ ≤ ∑ _ : Fin m, ε := Finset.sum_le_sum (fun i _ ↦ ha i)
        _ = _ := by simp [mul_comm])
  have hda : (∑ i, a i) = (m : ℝ)*d := by dsimp [d]; field_simp
  have hdb : (∑ j, b j) = (n : ℝ)*d := by
    dsimp [b,d,a]
    simp only [← Finset.sum_div, Finset.sum_sub_distrib]
    rw [← hs, Finset.sum_comm (f := fun i j ↦ p j i)]
    field_simp
  let q (i : Fin m) (j : Fin n) := p i j + a i + b j - d
  refine ⟨q, ?_, ?_, ?_⟩
  · intro i j
    have hh := hp i j
    obtain ⟨ha',ha''⟩ := abs_le.mp (ha i)
    obtain ⟨hb',hb''⟩ := abs_le.mp (hb j)
    obtain ⟨hd',hd''⟩ := abs_le.mp hd
    dsimp [q]
    constructor <;> linarith
  · intro i
    dsimp [q]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hdb]
    have h : (n : ℝ)*a i = r i - ∑ j, p i j := by dsimp [a]; field_simp
    linarith
  · intro j
    dsimp [q]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hda]
    have h : (m : ℝ)*b j = c j - ∑ i, p i j := by dsimp [b]; field_simp
    linarith

end GivenDegreeSeq.GraphLimit

namespace GivenDegreeSeq.GraphLimit

open scoped BigOperators

/-- Claim 6.3 reduces to rounding a feasible fractional contingency table.
The zero-dimension cases are included. -/
theorem claim_6_3_from_unit_rounding
    (round : ∀ (m n : ℕ) (u : Fin m → Fin n → ℝ)
      (a : Fin m → ℤ) (b : Fin n → ℤ),
      (∀ i j, 0 ≤ u i j ∧ u i j ≤ 1) →
      (∀ i, ∑ j, u i j = (a i : ℝ)) →
      (∀ j, ∑ i, u i j = (b j : ℝ)) →
      ∃ M : Matrix (Fin m) (Fin n) ℕ, (∀ i j, M i j ≤ 1) ∧
        (∀ i, ((∑ j, M i j : ℕ) : ℤ) = a i) ∧
        (∀ j, ((∑ i, M i j : ℕ) : ℤ) = b j))
    (m n : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (p : Fin m → Fin n → ℝ) (hp : ∀ i j, δ ≤ p i j ∧ p i j ≤ 1 - δ)
    (r : Fin m → ℤ) (c : Fin n → ℤ) (hsum : ∑ i, r i = ∑ j, c j)
    (hr : ∀ i, |(r i : ℝ) - ∑ j, p i j| ≤ 1 / 4 * δ ^ 2 * n)
    (hc : ∀ j, |(c j : ℝ) - ∑ i, p i j| ≤ 1 / 4 * δ ^ 2 * m) :
    ∃ M : Matrix (Fin m) (Fin n) ℕ, (∀ i j, M i j ≤ 1) ∧
      (∀ i, ((∑ j, M i j : ℕ) : ℤ) = r i) ∧
      (∀ j, ((∑ i, M i j : ℕ) : ℤ) = c j) := by
  by_cases hm : m = 0
  · subst m
    refine ⟨0, fun i _ ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
    have hh := hc j
    simp at hh
    exact_mod_cast hh.symm
  by_cases hn : n = 0
  · subst n
    refine ⟨0, fun _ j ↦ Fin.elim0 j, fun i ↦ ?_, fun j ↦ Fin.elim0 j⟩
    have hh := hr i
    simp at hh
    exact_mod_cast hh.symm
  have hsum' : (∑ i, (r i : ℝ)) = ∑ j, (c j : ℝ) := by exact_mod_cast hsum
  obtain ⟨q,hq,hqr,hqc⟩ := real_margins_of_close_margins m n
    (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) δ (1/4*δ^2)
    (by positivity) (by nlinarith [mul_nonneg hδ0.le (show 0 ≤ 1/2-δ by linarith)])
    p hp (fun i ↦ (r i : ℝ)) (fun j ↦ (c j : ℝ)) hsum' hr hc
  exact round m n q r c hq hqr hqc

end GivenDegreeSeq.GraphLimit


namespace GivenDegreeSeq.GraphLimit

/-- **Claim 6.3** (Chatterjee–Diaconis–Sly, arXiv:1005.1136v5, p. 27). Let `0 < δ < 1/2` and let
`(p_ij)` be an `m × n` matrix with `δ ≤ p_ij ≤ 1 − δ`. Suppose the integer sequences `(r_i)`,
`(c_j)` satisfy `Σ_i r_i = Σ_j c_j`, `|r_i − Σ_j p_ij| ≤ δ²n/4` for every row `i` and
`|c_j − Σ_i p_ij| ≤ δ²m/4` for every column `j`. Then there is a 0–1 contingency table with row
sums `(r_i)` and column sums `(c_j)`: an `m × n` matrix with entries in `{0, 1}` whose `i`-th row
sums to `r_i` and whose `j`-th column sums to `c_j`. -/
theorem claim_6_3 (m n : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (p : Fin m → Fin n → ℝ) (hp : ∀ i j, δ ≤ p i j ∧ p i j ≤ 1 - δ)
    (r : Fin m → ℤ) (c : Fin n → ℤ) (hsum : ∑ i, r i = ∑ j, c j)
    (hr : ∀ i, |(r i : ℝ) - ∑ j, p i j| ≤ 1 / 4 * δ ^ 2 * n)
    (hc : ∀ j, |(c j : ℝ) - ∑ i, p i j| ≤ 1 / 4 * δ ^ 2 * m) :
    ∃ M : Matrix (Fin m) (Fin n) ℕ, (∀ i j, M i j ≤ 1) ∧
      (∀ i, ((∑ j, M i j : ℕ) : ℤ) = r i) ∧ (∀ j, ((∑ i, M i j : ℕ) : ℤ) = c j) := by
  exact claim_6_3_from_unit_rounding (fun m n => ContingencyRounding.unit_rounding)
    m n δ hδ0 hδ1 p hp r c hsum hr hc

end GivenDegreeSeq.GraphLimit


open scoped BigOperators

theorem solution (m n : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (p : Fin m → Fin n → ℝ) (hp : ∀ i j, δ ≤ p i j ∧ p i j ≤ 1 - δ)
    (r : Fin m → ℤ) (c : Fin n → ℤ) (hsum : ∑ i, r i = ∑ j, c j)
    (hr : ∀ i, |(r i : ℝ) - ∑ j, p i j| ≤ 1 / 4 * δ ^ 2 * n)
    (hc : ∀ j, |(c j : ℝ) - ∑ i, p i j| ≤ 1 / 4 * δ ^ 2 * m) :
    ∃ M : Matrix (Fin m) (Fin n) ℕ, (∀ i j, M i j ≤ 1) ∧
      (∀ i, ((∑ j, M i j : ℕ) : ℤ) = r i) ∧ (∀ j, ((∑ i, M i j : ℕ) : ℤ) = c j) :=
  GivenDegreeSeq.GraphLimit.claim_6_3 m n δ hδ0 hδ1 p hp r c hsum hr hc


#print axioms solution
