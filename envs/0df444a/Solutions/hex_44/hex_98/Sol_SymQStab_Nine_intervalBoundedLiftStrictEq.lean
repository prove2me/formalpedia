-- Prove2me | solution 1 for SymQStab.Nine.intervalBoundedLiftStrictEq
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:52:41.444761+00:00
-- url     : https://prove2.me/submissions/46dd9c32-edae-4649-bd02-a02c7c9929d7

import Theorems.hex_cc.hex_95.Thm_SymQStab_Hull_split

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp Sq)
open SymQStab.Hull (fracPts)

-- The kernel and parity lemmas are adapted from the accepted proof of
-- SymQStab.Nine.convexEvenLift (submission 1caa31d5-2abd-4411-91f4-71974fd0132b).
private lemma noiseKernel_nonneg {N : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : Fin N → Bool) :
    0 ≤ noiseKernel ρ x y := by
  unfold noiseKernel
  refine Finset.prod_nonneg fun i _ => ?_
  have h1 : -1 ≤ ρ := (abs_le.mp hρ).1
  have h2 : ρ ≤ 1 := (abs_le.mp hρ).2
  split_ifs <;> linarith

private lemma sum_noiseKernel {N : ℕ} (ρ : ℝ) (x : Fin N → Bool) :
    ∑ y : Fin N → Bool, noiseKernel ρ x y = 1 := by
  unfold noiseKernel
  have h := Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
    if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2)
  rw [← h]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_bool]
  cases x i <;> simp <;> ring

private lemma abs_noiseOp_le_one {N : ℕ} {ρ : ℝ} {g : (Fin N → Bool) → ℝ}
    (hρ : |ρ| ≤ 1) (hg : IsBounded g) (x : Fin N → Bool) :
    |noiseOp ρ g x| ≤ 1 := by
  unfold noiseOp
  calc |∑ y, noiseKernel ρ x y * g y|
      ≤ ∑ y, |noiseKernel ρ x y * g y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, noiseKernel ρ x y * |g y| := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (noiseKernel_nonneg hρ x y)]
    _ ≤ ∑ y, noiseKernel ρ x y * 1 := by
        refine Finset.sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_left (hg y) (noiseKernel_nonneg hρ x y)
    _ = 1 := by simp [sum_noiseKernel]

private lemma noiseOp_coord {N : ℕ} (ρ : ℝ) (i : Fin N) (x : Fin N → Bool) :
    noiseOp ρ (fun y => if y i then (1 : ℝ) else -1) x = if x i then ρ else -ρ := by
  unfold noiseOp noiseKernel
  have hterm : ∀ y : Fin N → Bool,
      (∏ j, if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) * (if y i then (1 : ℝ) else -1) =
      ∏ j, (if j = i then (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) * (if y j then (1 : ℝ) else -1)
            else (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2)) := by
    intro y
    rw [← Finset.mul_prod_erase Finset.univ (fun j => if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2)
      (Finset.mem_univ i)]
    symm
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => if j = i then (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) * (if y j then (1 : ℝ) else -1)
                else (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2))
      (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : (∏ j ∈ Finset.univ.erase i,
        if j = i then (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) * (if y j then (1 : ℝ) else -1)
        else (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2)) =
        ∏ j ∈ Finset.univ.erase i, (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [(Finset.mem_erase.mp hj).1]
    rw [hrest]
    ring
  simp_rw [hterm]
  have hps := (Fintype.prod_sum (fun (j : Fin N) (b : Bool) =>
    if j = i then (if x j = b then (1 + ρ) / 2 else (1 - ρ) / 2) * (if b then (1 : ℝ) else -1)
    else (if x j = b then (1 + ρ) / 2 else (1 - ρ) / 2))).symm
  rw [hps]
  rw [Finset.prod_eq_single i]
  · simp only [↓reduceIte, Fintype.sum_bool]
    cases x i <;> simp <;> ring
  · intro j _ hji
    simp only [hji, ↓reduceIte, Fintype.sum_bool]
    cases x j <;> simp <;> ring
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma noiseOp_inv {N : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp ρ⁻¹ (noiseOp ρ f) x = f x := by
  unfold noiseOp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum : ∀ z : Fin N → Bool,
      (∑ y : Fin N → Bool, noiseKernel ρ⁻¹ x y * (noiseKernel ρ y z * f z)) =
        (if x = z then f z else 0) := by
    intro z
    have hmul : (∑ y : Fin N → Bool, noiseKernel ρ⁻¹ x y * (noiseKernel ρ y z * f z)) =
        (∑ y : Fin N → Bool, noiseKernel ρ⁻¹ x y * noiseKernel ρ y z) * f z := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hmul]
    have hker : ∑ y : Fin N → Bool, noiseKernel ρ⁻¹ x y * noiseKernel ρ y z =
        if x = z then 1 else 0 := by
      unfold noiseKernel
      have hprod : ∀ y : Fin N → Bool,
          (∏ i, if x i = y i then (1 + ρ⁻¹) / 2 else (1 - ρ⁻¹) / 2) *
          (∏ i, if y i = z i then (1 + ρ) / 2 else (1 - ρ) / 2) =
          ∏ i, (if x i = y i then (1 + ρ⁻¹) / 2 else (1 - ρ⁻¹) / 2) *
               (if y i = z i then (1 + ρ) / 2 else (1 - ρ) / 2) := fun y =>
        Finset.prod_mul_distrib.symm
      simp_rw [hprod]
      have hps := (Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
        (if x i = b then (1 + ρ⁻¹) / 2 else (1 - ρ⁻¹) / 2) *
        (if b = z i then (1 + ρ) / 2 else (1 - ρ) / 2))).symm
      rw [hps]
      have hcoord : ∀ i : Fin N,
          (∑ b : Bool, (if x i = b then (1 + ρ⁻¹) / 2 else (1 - ρ⁻¹) / 2) *
                       (if b = z i then (1 + ρ) / 2 else (1 - ρ) / 2)) =
          (if x i = z i then 1 else 0) := by
        intro i
        rw [Fintype.sum_bool]
        cases x i <;> cases z i <;> simp <;> field_simp <;> ring
      simp_rw [hcoord]
      by_cases hxz : x = z
      · subst hxz; simp
      · rw [if_neg hxz]
        have hne : ∃ i, x i ≠ z i := by
          by_contra! h
          exact hxz (funext h)
        obtain ⟨i, hi⟩ := hne
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hker]
    split_ifs <;> simp
  simp_rw [hsum]
  simp

private lemma noiseOp_injective {N : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0) :
    Function.Injective (noiseOp ρ : ((Fin N → Bool) → ℝ) → ((Fin N → Bool) → ℝ)) := by
  intro f g hfg
  ext x
  calc f x = noiseOp ρ⁻¹ (noiseOp ρ f) x := (noiseOp_inv hρ f x).symm
    _ = noiseOp ρ⁻¹ (noiseOp ρ g) x := by rw [hfg]
    _ = g x := noiseOp_inv hρ g x

private lemma sum_pm_one_ne_zero {α : Type*} [DecidableEq α] {s : Finset α}
    (hodd : Odd s.card) {f : α → ℝ} (hf : ∀ x ∈ s, f x = 1 ∨ f x = -1) :
    1 ≤ |∑ x ∈ s, f x| := by
  let s₁ := s.filter (fun x => f x = 1)
  let s₂ := s.filter (fun x => f x = -1)
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [s₁, s₂, Finset.mem_filter] at hx1 hx2
    linarith
  have hunion : s₁ ∪ s₂ = s := by
    ext x
    simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases hf x hx with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hcard : s₁.card + s₂.card = s.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsum : ∑ x ∈ s, f x = (s₁.card : ℝ) - (s₂.card : ℝ) := by
    rw [← hunion, Finset.sum_union hdisj]
    have hs1 : ∑ x ∈ s₁, f x = (s₁.card : ℝ) := by
      calc ∑ x ∈ s₁, f x = ∑ _x ∈ s₁, (1 : ℝ) :=
            Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
        _ = (s₁.card : ℝ) := by simp
    have hs2 : ∑ x ∈ s₂, f x = -(s₂.card : ℝ) := by
      calc ∑ x ∈ s₂, f x = ∑ _x ∈ s₂, (-1 : ℝ) :=
            Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
        _ = -(s₂.card : ℝ) := by simp
    rw [hs1, hs2]; ring
  have hne : s₁.card ≠ s₂.card := by
    intro heq
    rw [heq, ← two_mul] at hcard
    rcases hodd with ⟨m, hm⟩
    omega
  rw [hsum]
  have hcast : ((s₁.card : ℤ) - (s₂.card : ℤ)) ≠ 0 := by omega
  have habs_int : (1 : ℤ) ≤ |(s₁.card : ℤ) - (s₂.card : ℤ)| := Int.one_le_abs hcast
  exact_mod_cast habs_int

private lemma sq_neg (q t : ℝ) : Sq q (-t) = Sq q t := by
  unfold Sq
  rw [show 1 + -t = 1 - t by ring, show 1 - -t = 1 + t by ring, add_comm]

private lemma expect_const {N : ℕ} (c : ℝ) : expect (fun _ : Fin N → Bool => c) = c := by
  have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  simp [expect, h2N]

private lemma dictator_sq_value {N : ℕ} {f : (Fin N → Bool) → ℝ} (q ρ : ℝ)
    (hdict : IsDictator f) : expect (fun x => Sq q (noiseOp ρ f x)) = Sq q |ρ| := by
  have hcoord (i : Fin N) (x : Fin N → Bool) :
      Sq q (noiseOp ρ (fun y => if y i then 1 else -1) x) = Sq q |ρ| := by
    rw [noiseOp_coord]
    rcases le_or_gt 0 ρ with h | h
    · rw [abs_of_nonneg h]; cases x i <;> simp [sq_neg]
    · rw [abs_of_neg h]; cases x i <;> simp [sq_neg]
  have hpoint : ∀ x, Sq q (noiseOp ρ f x) = Sq q |ρ| := by
    intro x
    rcases hdict with ⟨i, hi | hi⟩
    · rw [funext hi]; exact hcoord i x
    · have hf : f = fun y => -(if y i then (1 : ℝ) else -1) := by
        ext y; rw [hi y]; cases y i <;> norm_num
      rw [hf]
      have hneg : noiseOp ρ (fun y => -(if y i then (1 : ℝ) else -1)) x =
          -noiseOp ρ (fun y => if y i then 1 else -1) x := by
        unfold noiseOp
        simp [Finset.sum_neg_distrib]
      rw [hneg, sq_neg]
      exact hcoord i x
  simpa only [hpoint] using (expect_const (N := N) (Sq q |ρ|))

private lemma boolean_or_split {N : ℕ} (hN : 0 < N) (f : (Fin N → Bool) → ℝ)
    (hbal : IsBalanced f) (hbounded : IsBounded f) :
    IsBoolean f ∨ 1 < (fracPts f).card := by
  classical
  by_cases h : 1 < (fracPts f).card
  · exact Or.inr h
  left
  have hcard : (fracPts f).card ≤ 1 := by omega
  intro x
  refine (abs_eq (by norm_num : 0 ≤ (1 : ℝ))).mp (le_antisymm (hbounded x) ?_)
  by_contra! hx
  have hxmem : x ∈ fracPts f := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
  have hsingle : fracPts f = {x} := by
    symm
    refine Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hxmem) ?_
    simpa using hcard
  let others := (Finset.univ : Finset (Fin N → Bool)).erase x
  have hcount : others.card = 2 ^ N - 1 := by
    simp [others]
  have hodd : Odd others.card := by
    rw [hcount]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
    rw [hm, pow_succ]
    have hp : 0 < 2 ^ m := by positivity
    exact ⟨2 ^ m - 1, by omega⟩
  have hbool : ∀ y ∈ others, f y = 1 ∨ f y = -1 := by
    intro y hy
    refine (abs_eq (by norm_num : 0 ≤ (1 : ℝ))).mp (le_antisymm (hbounded y) ?_)
    apply le_of_not_gt
    intro hyf
    have hymem : y ∈ fracPts f := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyf⟩
    rw [hsingle, Finset.mem_singleton] at hymem
    exact (Finset.mem_erase.mp hy).1 hymem
  have hsum := sum_pm_one_ne_zero hodd hbool
  have hrest : ∑ y ∈ others, f y = -f x := by
    have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ x)
    change f x + ∑ y ∈ others, f y = ∑ y, f y at h
    rw [show ∑ y, f y = 0 from hbal] at h
    linarith
  rw [hrest, abs_neg] at hsum
  exact (not_lt_of_ge hsum) hx

private lemma strict_mix {N : ℕ} {q ρ a b : ℝ} {f g h : (Fin N → Bool) → ℝ}
    (hc : StrictConvexOn ℝ (Set.Icc (-1) 1) (Sq q)) (hr : |ρ| ≤ 1) (hρ : ρ ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hmix : ∀ x, f x = a * g x + b * h x) (hg : IsBounded g) (hh : IsBounded h)
    (hne : g ≠ h) :
    expect (fun x => Sq q (noiseOp ρ f x)) <
      a * expect (fun x => Sq q (noiseOp ρ g x)) +
        b * expect (fun x => Sq q (noiseOp ρ h x)) := by
  have hop (x : Fin N → Bool) : noiseOp ρ f x = a * noiseOp ρ g x + b * noiseOp ρ h x := by
    unfold noiseOp
    simp only [hmix, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hgmem (x : Fin N → Bool) : noiseOp ρ g x ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp (abs_noiseOp_le_one hr hg x)
  have hhmem (x : Fin N → Bool) : noiseOp ρ h x ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp (abs_noiseOp_le_one hr hh x)
  have hpoint : ∃ x, noiseOp ρ g x ≠ noiseOp ρ h x := by
    by_contra! hall
    exact hne (noiseOp_injective hρ (funext hall))
  obtain ⟨x, hx⟩ := hpoint
  have hs : ∑ y, Sq q (noiseOp ρ f y) <
      ∑ y, (a * Sq q (noiseOp ρ g y) + b * Sq q (noiseOp ρ h y)) := by
    apply Finset.sum_lt_sum
    · intro y _
      rw [hop]
      exact hc.convexOn.2 (hgmem y) (hhmem y) ha.le hb.le hab
    · refine ⟨x, Finset.mem_univ _, ?_⟩
      rw [hop]
      exact hc.2 (hgmem x) (hhmem x) hx ha hb hab
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  unfold expect
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_lt_div_of_pos_right hs (by positivity)

theorem solution :
    ∀ (q : ℝ), 1 < q → StrictConvexOn ℝ (Set.Icc (-1) 1) (Sq q) →
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < |ρ| → |ρ| < 1 →
      expect (fun x => Sq q (noiseOp ρ f x)) < Sq q |ρ|) →
    ((∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → ¬ IsDictator f → 0 < |ρ| → |ρ| < 1 →
      expect (fun x => Sq q (noiseOp ρ f x)) < Sq q |ρ|) ∧
     (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 →
      (expect (fun x => Sq q (noiseOp ρ f x)) = Sq q |ρ| ↔ IsDictator f))) := by
  intro q _ hconv hBoolean
  have hstrict (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ)
      (hbal : IsBalanced f) (hbounded : IsBounded f) (hnondict : ¬ IsDictator f)
      (hpos : 0 < |ρ|) (hlt : |ρ| < 1) :
      expect (fun x => Sq q (noiseOp ρ f x)) < Sq q |ρ| := by
    classical
    by_cases hN : N = 0
    · subst N
      have hf (x : Fin 0 → Bool) : f x = 0 := by
        have hs : ∑ y, f y = f x := by
          refine Finset.sum_eq_single_of_mem x (Finset.mem_univ x) ?_
          intro y _ hy
          exact (hy (Subsingleton.elim _ _)).elim
        exact hs.symm.trans hbal
      have hzero (x : Fin 0 → Bool) : noiseOp ρ f x = 0 := by simp [noiseOp, hf]
      rw [show expect (fun x => Sq q (noiseOp ρ f x)) = Sq q 0 by
        simpa only [hzero] using (expect_const (N := 0) (Sq q 0))]
      have hmem : |ρ| ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hlt.le⟩
      have hnmem : -|ρ| ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hmid := hconv.2 hnmem hmem (show -|ρ| ≠ |ρ| by linarith)
        (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
      simp only [smul_eq_mul, sq_neg] at hmid
      rwa [show (1 / 2 : ℝ) * -|ρ| + 1 / 2 * |ρ| = 0 by ring,
        ← add_mul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_mul] at hmid
    have hρ : ρ ≠ 0 := abs_pos.mp hpos
    have ih : ∀ k (g : (Fin N → Bool) → ℝ), (fracPts g).card = k →
        IsBalanced g → IsBounded g → ¬ IsDictator g →
        expect (fun x => Sq q (noiseOp ρ g x)) < Sq q |ρ| := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro g hcard hgBal hgBdd hgND
        rcases boolean_or_split (Nat.pos_of_ne_zero hN) g hgBal hgBdd with hgBool | hgSplit
        · exact hBoolean N g ρ hgBal hgBool hgND hpos hlt
        obtain ⟨g₁, g₂, a, b, ha, hb, hab, hmix, hbal₁, hbdd₁, hbal₂, hbdd₂, hcard₁, hcard₂⟩ :=
          SymQStab.Hull.split N g hgBal hgBdd hgSplit
        have hne : g₁ ≠ g₂ := by
          intro heq
          have hsame : g = g₁ := funext fun x => by
            rw [hmix x, ← heq, ← add_mul, hab, one_mul]
          exact (ne_of_lt hcard₁) (by rw [hsame])
        have child_le (w : (Fin N → Bool) → ℝ) (hwBal : IsBalanced w) (hwBdd : IsBounded w)
            (hwcard : (fracPts w).card < (fracPts g).card) :
            expect (fun x => Sq q (noiseOp ρ w x)) ≤ Sq q |ρ| := by
          by_cases hwD : IsDictator w
          · exact (dictator_sq_value q ρ hwD).le
          · exact (ih _ (hcard ▸ hwcard) w rfl hwBal hwBdd hwD).le
        calc
          expect (fun x => Sq q (noiseOp ρ g x)) <
              a * expect (fun x => Sq q (noiseOp ρ g₁ x)) +
                b * expect (fun x => Sq q (noiseOp ρ g₂ x)) :=
            strict_mix hconv hlt.le hρ ha hb hab hmix hbdd₁ hbdd₂ hne
          _ ≤ a * Sq q |ρ| + b * Sq q |ρ| := add_le_add
            (mul_le_mul_of_nonneg_left (child_le g₁ hbal₁ hbdd₁ hcard₁) ha.le)
            (mul_le_mul_of_nonneg_left (child_le g₂ hbal₂ hbdd₂ hcard₂) hb.le)
          _ = Sq q |ρ| := by rw [← add_mul, hab, one_mul]
    exact ih _ f rfl hbal hbounded hnondict
  refine ⟨hstrict, ?_⟩
  intro N f ρ hbal hbdd hpos hlt
  exact ⟨fun heq => by
    by_contra hnd
    exact (ne_of_lt (hstrict N f ρ hbal hbdd hnd hpos hlt)) heq,
    dictator_sq_value q ρ⟩
