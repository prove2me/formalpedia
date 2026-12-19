-- Prove2me | solution 1 for MultidimBFM.theorem_3_6
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:19:26.743596+00:00
-- url     : https://prove2.me/submissions/dfeb6edb-bbe1-4317-8882-dbe80dbd7a8e

import Mathlib
import Definitions.hex_cb.hex_6a.Def_MultidimBFM_Mechanism
open MultidimBFM

open MeasureTheory Finset
open scoped BigOperators
set_option maxHeartbeats 1000000

private noncomputable def ratio : ℝ := Real.exp (-1)

private theorem ratio_pos : 0 < ratio := Real.exp_pos _
private theorem ratio_half : 2 * ratio < 1 := by
  have hh := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
  rw [ratio, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  linarith

private theorem grid (m : ℕ) (hm : 0 < m) :
    ∃ t : Fin m → ℝ, (∀ j, 0 ≤ t j ∧ t j ≤ 1) ∧
      (∀ j, ((j.val : ℝ) + 1) * (1 - t j) ≤ m * ratio + 1) ∧
      (𝔼 j, t j) ≤ 1 - 2 * ratio := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let y := (m : ℝ) * ratio
  have hy : 0 < y := mul_pos hm' ratio_pos
  have hy' : y ≤ m := mul_le_of_le_one_right hm'.le (by linarith [ratio_half])
  let f (x : ℝ) := if y ≤ x then x - y - y * Real.log (x / y) else 0
  let p (j : ℕ) : ℝ := if y ≤ j then 1 - y / j else 0
  have nn (x : ℝ) : 0 ≤ f x := by
    unfold f
    split
    · rename_i h
      have hh := Real.log_le_sub_one_of_pos (div_pos (hy.trans_le h) hy)
      have h' := mul_le_mul_of_nonneg_left hh hy.le
      rw [mul_sub, mul_div_cancel₀ _ hy.ne'] at h'
      linarith
    · exact le_rfl
  have step (j : ℕ) : p j ≤ f (↑(j+1)) - f j := by
    by_cases h : y ≤ j
    · have hj := hy.trans_le h
      have h1 : y ≤ (j : ℝ) + 1 := by linarith
      simp only [p, f, Nat.cast_add, Nat.cast_one, if_pos h, if_pos h1]
      rw [Real.log_div (by positivity) hy.ne', Real.log_div hj.ne' hy.ne']
      have hlog := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < j + 1) hj)
      rw [Real.log_div (by positivity) hj.ne', add_div, div_self hj.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hy.le
      rw [mul_sub y (1 + 1 / (j : ℝ)), mul_add, mul_one_div] at hmul
      linarith
    · have hz : f j = 0 := if_neg h
      rw [show p j = 0 from if_neg h, hz, sub_zero]
      exact nn _
  refine ⟨fun j => p j, ?_, ?_, ?_⟩
  · intro j
    dsimp only [p]
    split
    · rename_i h
      exact ⟨sub_nonneg.mpr ((div_le_one (hy.trans_le h)).mpr h), sub_le_self _ (by positivity)⟩
    · norm_num
  · intro j
    change ((j.val : ℝ) + 1) * (1 - p j) ≤ y + 1
    unfold p
    split
    · rename_i h
      rw [sub_sub_cancel, add_mul, mul_div_cancel₀ _ (hy.trans_le h).ne', one_mul]
      linarith [(div_le_one (hy.trans_le h)).mpr h]
    · rename_i h
      linarith [lt_of_not_ge h]
  · have hh := sum_le_sum (s := range m) (fun j _ => step j)
    rw [sum_range_sub (fun j => f j)] at hh
    have hz : f 0 = 0 := if_neg (not_le.mpr hy)
    have hlog : Real.log (m / y) = 1 := by
      rw [Real.log_div hm'.ne' hy.ne', show y = m * ratio by rfl,
        Real.log_mul hm'.ne' ratio_pos.ne', ratio, Real.log_exp]
      ring
    have he : f m = (1 - 2 * ratio) * m := by
      simp only [f, if_pos hy', hlog]; unfold y; ring
    rw [Nat.cast_zero, hz, sub_zero, he] at hh
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_le_iff₀ hm',
      Fin.sum_univ_eq_sum_range p m]
    exact hh

private abbrev Draw (n m : ℕ) := Fin n → Fin m

private def swapDraw {n m : ℕ} (i : Fin n) :
    (Draw n m × Fin m) ≃ (Draw n m × Fin m) where
  toFun z := (Function.update z.1 i z.2, z.1 i)
  invFun z := (Function.update z.1 i z.2, z.1 i)
  left_inv := by rintro ⟨x,j⟩; simp
  right_inv := by rintro ⟨x,j⟩; simp

private theorem resample {n m : ℕ} [NeZero m] (i : Fin n) (f : Draw n m → ℝ) :
    (𝔼 x, f x) = 𝔼 x, 𝔼 j, f (Function.update x i j) := by
  have h := Fintype.expect_equiv (swapDraw (m := m) i)
    (fun z => f (Function.update z.1 i z.2)) (fun z => f z.1) (fun _ => rfl)
  rw [← univ_product_univ,
    expect_product' _ _ (fun x j => f (Function.update x i j)),
    expect_product' _ _ (fun x (_ : Fin m) => f x)] at h
  simpa only [Fintype.expect_const] using h.symm

private theorem variance {n m : ℕ} [NeZero m] (t : Fin m → ℝ) (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1) :
    (𝔼 x : Draw n m, ((∑ i, t (x i)) - n * (𝔼 j, t j)) ^ 2) ≤ n := by
  let b := 𝔼 j, t j
  have hb0 : 0 ≤ b := by simpa only [Fintype.expect_const] using
    (expect_le_expect (s := univ) (fun j _ => (ht j).1))
  have hb1 : b ≤ 1 := by simpa only [Fintype.expect_const] using
    (expect_le_expect (s := univ) (fun j _ => (ht j).2))
  let z := fun (x : Draw n m) (i : Fin n) => t (x i) - b
  have hvar (i j : Fin n) : (𝔼 x, z x i * z x j) ≤ if j = i then (1 : ℝ) else 0 := by
    split
    · rename_i h
      subst j
      have hpoint (x : Draw n m) : z x i * z x i ≤ 1 := by
        dsimp only [z]
        nlinarith [(ht (x i)).1, (ht (x i)).2]
      simpa only [Fintype.expect_const] using (expect_le_expect (s := univ) (fun x _ => hpoint x))
    · rename_i h
      rw [resample i]
      have he (x : Draw n m) : (𝔼 l, z (Function.update x i l) i * z (Function.update x i l) j) = 0 := by
        simp only [z, Function.update_self, Function.update_of_ne h, ← expect_mul,
          expect_sub_distrib, Fintype.expect_const, b, sub_self, zero_mul]
      simp_rw [he]
      simp
  have hsq (x : Draw n m) : ((∑ i, t (x i)) - n * (𝔼 j, t j)) ^ 2 =
      ∑ i, ∑ j, z x i * z x j := by
    have h : (∑ i, z x i) = (∑ i, t (x i)) - n * (𝔼 j, t j) := by
      simp [z, b, sum_sub_distrib]
    rw [← h, sq, sum_mul]
    simp_rw [mul_sum]
  simp_rw [hsq, expect_sum_comm]
  calc
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, if j = i then (1 : ℝ) else 0 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hvar i j
    _ = _ := by simp

private noncomputable def profile {n m : ℕ} (t : Fin m → ℝ) (x : Draw n m) : Profile n n :=
  fun i S => if i ∈ S then t (x i) else 0

private theorem own_single {n : ℕ} (i : Fin n) : G id i = {i} := by ext; simp [G]

private theorem valid {n m : ℕ} (t : Fin m → ℝ) (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1) (x : Draw n m) :
    InClass (additiveCostClass id) (profile t x) := by
  intro i
  refine ⟨fun _ => t (x i), fun _ => (ht _).1, fun S => ?_⟩
  rw [own_single, inter_comm, singleton_inter]
  by_cases h : i ∈ S <;> simp [profile, h]

private noncomputable def qty (n : ℕ) (S : Finset (Fin n)) : ℝ := S.card

private theorem countWins {n : ℕ} (S : Finset (Fin n)) :
    (∑ i, if i ∈ S then (1 : ℝ) else 0) = qty n S := by
  rw [← sum_filter, show univ.filter (fun i => i ∈ S) = S by ext; simp]
  simp [qty]

private theorem lineBound {n m : ℕ} [NeZero m] (t : Fin m → ℝ)
    (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1)
    (hp : ∀ j, ((j.val : ℝ) + 1) * (1 - t j) ≤ m * ratio + 1)
    {B : ℝ} {M : DetMech n n} (hM : M.IsBF id (additiveCostClass id) B)
    (i : Fin n) (x : Draw n m) :
    (𝔼 j, ((if i ∈ M.alloc (profile t (Function.update x i j)) then (1 : ℝ) else 0) -
      M.pay (profile t (Function.update x i j)) i)) ≤ ratio + 1 / m := by
  let c := fun j => profile t (Function.update x i j)
  let W := univ.filter fun j => i ∈ M.alloc (c j)
  have hc (j) : InClass (additiveCostClass id) (c j) := valid t ht _
  have he (j) (S) : c j i (S ∩ G id i) = if i ∈ S then t j else 0 := by
    simp [c, profile, own_single]
  have hir (j) : (if i ∈ M.alloc (c j) then t j else 0) ≤ M.pay (c j) i := by
    have h := hM.2.1 (c j) (hc j) i
    rw [DetMech.utility, he] at h
    exact sub_nonneg.mp h
  let gain := fun j => (if i ∈ M.alloc (c j) then (1 : ℝ) else 0) - M.pay (c j) i
  have hsub : ∑ j, gain j ≤ ∑ j ∈ W, gain j := by
    unfold W
    rw [sum_filter]
    apply sum_le_sum
    intro j _
    split
    · exact le_rfl
    · rename_i hn
      have h := hir j
      simp only [if_neg hn] at h
      simpa [gain, hn] using h
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  change (𝔼 j, gain j) ≤ _
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_le_iff₀ hm, add_mul,
    one_div_mul_cancel hm.ne', mul_comm ratio]
  refine hsub.trans ?_
  by_cases hn : W.Nonempty
  · let a := W.max' hn
    have ha : i ∈ M.alloc (c a) := (mem_filter.mp (W.max'_mem hn)).2
    have hpay (j) (hj : j ∈ W) : gain j ≤ 1 - t a := by
      have hj' := (mem_filter.mp hj).2
      have htr := hM.1 (c j) (hc j) i _ (hc a i)
      have hup : Function.update (c j) i (c a i) = c a := by
        funext l
        by_cases hl : l = i
        · subst l; simp
        · funext S
          simp [Function.update_of_ne hl, c, profile, hl]
      rw [hup, DetMech.utility, DetMech.utility, he, he, if_pos ha, if_pos hj'] at htr
      have h := hir a
      rw [if_pos ha] at h
      rw [show gain j = 1 - M.pay (c j) i by simp [gain, hj']]
      linarith
    have hc' : W.card ≤ a.val + 1 := by
      have h : W.image Fin.val ⊆ range (a.val + 1) := by
        intro z hz
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
        exact mem_range.mpr (Nat.lt_succ_of_le (W.le_max' j hj))
      simpa [card_image_of_injective _ Fin.val_injective] using card_le_card h
    refine (sum_le_sum hpay).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hc' : (W.card : ℝ) ≤ a.val + 1)
      (sub_nonneg.mpr (ht a).2)).trans (hp a)
  · rw [not_nonempty_iff_eq_empty.mp hn, sum_empty]
    exact add_nonneg (mul_nonneg hm.le ratio_pos.le) zero_le_one

private theorem averageBound {n m : ℕ} [NeZero m] (t : Fin m → ℝ)
    (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1)
    (hp : ∀ j, ((j.val : ℝ) + 1) * (1 - t j) ≤ m * ratio + 1)
    {B : ℝ} {M : DetMech n n} (hM : M.IsBF id (additiveCostClass id) B) :
    (𝔼 x : Draw n m, qty n (M.alloc (profile t x))) ≤ n * (ratio + 1 / m) + B := by
  let gain := fun (x : Draw n m) i =>
    (if i ∈ M.alloc (profile t x) then (1 : ℝ) else 0) - M.pay (profile t x) i
  have hi (i) : (𝔼 x, gain x i) ≤ ratio + 1 / m := by
    rw [resample i]
    refine (expect_le_expect (g := fun _ => ratio + 1 / m)
      (fun x _ => lineBound t ht hp hM i x)).trans ?_
    rw [Fintype.expect_const]
  have hpoint (x : Draw n m) : qty n (M.alloc (profile t x)) ≤ (∑ i, gain x i) + B := by
    simp only [gain, sum_sub_distrib, countWins]
    linarith [hM.2.2.2 _ (valid t ht x)]
  refine (expect_le_expect (s := univ) (fun x _ => hpoint x)).trans ?_
  rw [expect_add_distrib, Fintype.expect_const, expect_sum_comm]
  have h := sum_le_sum (s := univ) (fun i _ => hi i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact add_le_add_left h _

private theorem mixedBound {n m : ℕ} [NeZero m] (t : Fin m → ℝ)
    (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1)
    (hp : ∀ j, ((j.val : ℝ) + 1) * (1 - t j) ≤ m * ratio + 1)
    {B : ℝ} {μ : Measure (DetMech n n)} (hμ : IsUnivBFMeasure id (additiveCostClass id) B μ) :
    (𝔼 x : Draw n m, univExpValue μ (qty n) (profile t x)) ≤ n * (ratio + 1 / m) + B := by
  letI := hμ.1
  letI : MeasurableSpace (Finset (Fin n)) := ⊤
  let F := fun (x : Draw n m) (M : DetMech n n) => qty n (M.alloc (profile t x))
  have hi (x) : Integrable (F x) μ := by
    have ha : Measurable (DetMech.alloc (n := n) (k := n)) := measurable_iff_comap_le.mpr le_rfl
    have hq : Measurable (qty n) := fun _ _ => trivial
    have hf : Measurable (F x) := hq.comp ((measurable_pi_apply (profile t x)).comp ha)
    apply Integrable.mono' (integrable_const (n : ℝ)) hf.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro M
    simp only [F, qty, Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin _)
  let N := (Fintype.card (Draw n m) : ℝ)
  let L := (n : ℝ) * (ratio + 1 / m) + B
  have hN : 0 < N := by unfold N; positivity
  have hsum : (∫ M, ∑ x, F x M ∂μ) ≤ ∫ _ : DetMech n n, L * N ∂μ := by
    apply integral_mono_ae (integrable_finsetSum _ (fun x _ => hi x)) (integrable_const _)
    filter_upwards [hμ.2] with M hM
    apply (div_le_iff₀ hN).mp
    simpa only [Fintype.expect_eq_sum_div_card] using averageBound t ht hp hM
  rw [integral_finsetSum _ (fun x _ => hi x), integral_const] at hsum
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hN]
  simp only [probReal_univ, one_smul] at hsum
  exact hsum

private theorem benchmark {n m : ℕ} (hn : 1 < n) (t : Fin m → ℝ) (x : Draw n m) (B : ℝ)
    (hc : ∑ i, t (x i) ≤ B) : (n : ℝ) - 1 ≤ optBench id (qty n) B (profile t x) := by
  have h : totalCost id (profile t x) univ ≤ B := by simpa [totalCost, profile, own_single]
  let F := univ.filter fun S => totalCost id (profile t x) S ≤ B
  have hm : univ ∈ F := mem_filter.mpr ⟨mem_univ _, h⟩
  rw [optBench, fmax, dif_pos (show F.Nonempty from ⟨_, hm⟩)]
  refine le_trans ?_ (le_sup' (vMinusOne id (qty n)) hm)
  have he : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  rw [vMinusOne, fmin, dif_pos he]
  apply le_inf'
  intro i _
  rw [qty, own_single, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_singleton, Nat.cast_sub hn.le, Nat.cast_one]

theorem solution :
    ∀ β : ℝ, 1 - Real.exp (-1) < β → ∃ (n k : ℕ) (owner : Fin n → Fin k)
      (v : Finset (Fin n) → ℝ), IsValuation v ∧ IsAdditive v ∧ ∃ B : ℝ, 0 < B ∧
        ∀ μ : MeasureTheory.Measure (DetMech n k),
          IsUnivBFMeasure owner (additiveCostClass owner) B μ →
          ∃ c, InClass (additiveCostClass owner) c ∧ 0 < optBench owner v B c ∧
            univExpValue μ v c < β * optBench owner v B c := by
  classical
  intro β hβ
  change 1 - ratio < β at hβ
  have hb : 0 < β := by linarith [ratio_half]
  let δ := (β - (1 - ratio)) / 3
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm' : 0 < (m : ℝ) := (by positivity : 0 < 1 / δ).trans hm
  have hm0 : 0 < m := by exact_mod_cast hm'
  letI : NeZero m := ⟨hm0.ne'⟩
  have hmd : 1 / (m : ℝ) ≤ δ := by
    rw [div_le_iff₀ hm']
    have h := (div_lt_iff₀ hd).mp hm
    linarith
  obtain ⟨t, ht, hp, he⟩ := grid m hm0
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((β + β / δ ^ 2) / δ))
  have h1 : 1 < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hn1 : 1 < n := by exact_mod_cast h1
  have hlarge := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hn)
  let B := (n : ℝ) * (1 - 2 * ratio + δ)
  have hB : 0 < B := mul_pos hn0 (by linarith [ratio_half])
  refine ⟨n, n, id, qty n, ⟨by simp [qty], fun _ => by unfold qty; positivity⟩,
    ⟨fun _ => 1, fun _ => by simp [qty]⟩, B, hB, ?_⟩
  intro μ hμ
  by_contra! hbad
  let z := fun (x : Draw n m) => (∑ i, t (x i)) - n * (𝔼 j, t j)
  let L := β / (n * δ ^ 2)
  have hL : 0 < L := by unfold L; positivity
  have hpoint (x : Draw n m) : β * (n - 1 : ℝ) ≤
      univExpValue μ (qty n) (profile t x) + L * (z x) ^ 2 := by
    have hpos : 0 ≤ univExpValue μ (qty n) (profile t x) := by
      apply integral_nonneg
      intro M
      unfold qty
      positivity
    by_cases hx : ∑ i, t (x i) ≤ B
    · have h := benchmark hn1 t x B hx
      exact le_add_of_le_of_nonneg ((mul_le_mul_of_nonneg_left h hb.le).trans
        (hbad _ (valid t ht x) (by linarith))) (by positivity)
    · have hdev : n * δ ≤ z x := by
        dsimp [z]
        unfold B at hx
        nlinarith [mul_le_mul_of_nonneg_left he hn0.le]
      have hsq := pow_le_pow_left₀ (by positivity) hdev 2
      have heq : L * ((n : ℝ) * δ) ^ 2 = β * n := by unfold L; field_simp
      nlinarith only [hb, hpos, heq, mul_le_mul_of_nonneg_left hsq hL.le]
  have hall := expect_le_expect (s := univ) (fun x _ => hpoint x)
  rw [Fintype.expect_const, expect_add_distrib, ← mul_expect] at hall
  have hvar : (𝔼 x, (z x) ^ 2) ≤ n := variance t ht
  have hbound := hall.trans (add_le_add (mixedBound t ht hp hμ) (mul_le_mul_of_nonneg_left hvar hL.le))
  have hLn : L * n = β / δ ^ 2 := by unfold L; field_simp
  rw [hLn] at hbound
  unfold B at hbound
  have hδ : β = 1 - ratio + 3 * δ := by unfold δ; ring
  nlinarith only [hbound, hlarge, mul_le_mul_of_nonneg_left hmd hn0.le,
    congrArg ((n : ℝ) * ·) hδ]
