-- Prove2me | solution 1 for OnlineSelfishLB.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T00:37:22.327488+00:00
-- url     : https://prove2.me/submissions/d5c4fd7e-6c79-49ff-b19c-fbab3eedb61c

import Mathlib
import Definitions.hex_fd.hex_6f.Def_OnlineSelfishLB_Model
import Definitions.hex_27.hex_e4.Def_OnlineSelfishLB_SpeedSizeFeasible

-- ===== Solutions.Work.L15A =====
section
/-!
# Lemma 15, part A: basic facts on `ℓq` norms, `OPT`, and the Chernoff bound for a set of machines
-/

open OnlineSelfishLB Finset

namespace L15

theorem sum_prod {m n : ℕ} (f : Fin n → Fin m → ℝ) :
    ∑ ω : Fin n → Fin m, ∏ j, f j (ω j) = ∏ j, ∑ i, f j i := by
  rw [Finset.prod_univ_sum]; simp [Fintype.piFinset_univ]

theorem rp_nonneg {m n : ℕ} {x : Fin m → Fin n → ℝ} (hx : IsFracAlloc x)
    (ω : Fin n → Fin m) : 0 ≤ roundProb x ω :=
  Finset.prod_nonneg (fun j _ => hx.1 _ _)

theorem rp_sum {m n : ℕ} {x : Fin m → Fin n → ℝ} (hx : IsFracAlloc x) :
    ∑ ω, roundProb x ω = 1 := by
  unfold roundProb
  rw [sum_prod (fun j i => x i j)]
  simp [hx.2]

theorem rp_fac {m n : ℕ} {x : Fin m → Fin n → ℝ} (hx : IsFracAlloc x) (ω : Fin n → Fin m)
    (hω : 0 < roundProb x ω) (j : Fin n) : 0 < x (ω j) j := by
  rcases lt_or_eq_of_le (hx.1 (ω j) j) with h | h
  · exact h
  · exfalso
    have : roundProb x ω = 0 := by
      unfold roundProb
      exact Finset.prod_eq_zero (Finset.mem_univ j) h.symm
    linarith

theorem sum_biUnion_le {ι α : Type*} [DecidableEq α] [DecidableEq ι] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg (fun x _ => hf x)
    linarith

/-- `e^a ≤ 1 + 2a` on `[0, 1]`. -/
theorem exp_le (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : Real.exp a ≤ 1 + 2 * a := by
  have hc := convexOn_exp.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (0 : ℝ)) h0 (by linarith : 0 ≤ 1 - a)
    (by ring)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, Real.exp_zero] at hc
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith

/-! ## `ℓq` norms -/

theorem coord_le_lq {m : ℕ} {q : ℝ} (hq : 0 < q) (v : Fin m → ℝ) (i : Fin m) :
    |v i| ≤ lqNorm q v := by
  unfold lqNorm
  have h1 : |v i| ^ q ≤ ∑ k, |v k| ^ q :=
    Finset.single_le_sum (f := fun k => |v k| ^ q)
      (fun k _ => Real.rpow_nonneg (abs_nonneg _) q) (Finset.mem_univ i)
  have h2 : (|v i| ^ q) ^ (1 / q) ≤ (∑ k, |v k| ^ q) ^ (1 / q) :=
    Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) q) h1 (by positivity)
  rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hq.ne', Real.rpow_one] at h2

theorem lq_nonneg {m : ℕ} (q : ℝ) (v : Fin m → ℝ) : 0 ≤ lqNorm q v := by
  unfold lqNorm
  exact Real.rpow_nonneg (Finset.sum_nonneg (fun k _ => Real.rpow_nonneg (abs_nonneg _) q)) _

/-- `x^q ≤ B^{q-1} x` for `0 ≤ x ≤ B`, `q ≥ 1`. -/
theorem rpow_le_mul {q x B : ℝ} (hq : 1 ≤ q) (hx : 0 ≤ x) (hxB : x ≤ B) :
    x ^ q ≤ B ^ (q - 1) * x := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h, Real.zero_rpow (by linarith)]; simp
  · have e : x ^ q = x ^ (q - 1) * x := by
      rw [Real.rpow_sub_one h.ne']; field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_right _ hx
    exact Real.rpow_le_rpow hx hxB (by linarith)

/-- `‖v‖_q ≤ ‖v‖_1` for nonnegative `v`, `q ≥ 1`. -/
theorem lq_le_sum {m : ℕ} {q : ℝ} (hq : 1 ≤ q) (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) :
    lqNorm q v ≤ ∑ i, v i := by
  unfold lqNorm
  set S := ∑ i, v i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => hv i)
  have h1 : ∑ i, |v i| ^ q ≤ S ^ q := by
    calc ∑ i, |v i| ^ q ≤ ∑ i, S ^ (q - 1) * v i := by
          apply Finset.sum_le_sum; intro i _
          rw [abs_of_nonneg (hv i)]
          exact rpow_le_mul hq (hv i) (Finset.single_le_sum (fun k _ => hv k) (Finset.mem_univ i))
      _ = S ^ (q - 1) * S := by rw [Finset.mul_sum]
      _ = S ^ q := by
          rcases eq_or_lt_of_le hS0 with h | h
          · rw [← h, mul_zero, Real.zero_rpow (by linarith : q ≠ 0)]
          · rw [Real.rpow_sub_one h.ne']; field_simp
  calc (∑ i, |v i| ^ q) ^ (1 / q) ≤ (S ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) q)) h1
          (by have : 0 < q := by linarith
              positivity)
    _ = S := by
        rw [← Real.rpow_mul hS0, mul_one_div_cancel (by linarith : q ≠ 0), Real.rpow_one]

/-- Power mean: `∑_{i∈G} f_i ≤ |G|^{1-1/r} (∑_{i∈G} f_i^r)^{1/r}` for `f ≥ 0`, `r ≥ 1`. -/
theorem pmean {ι : Type*} (G : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ G, 0 ≤ f i) {r : ℝ}
    (hr : 1 ≤ r) :
    ∑ i ∈ G, f i ≤ (G.card : ℝ) ^ (1 - 1 / r) * (∑ i ∈ G, f i ^ r) ^ (1 / r) := by
  rcases G.eq_empty_or_nonempty with hG | hG
  · subst hG; simp only [Finset.sum_empty]
    positivity
  set N : ℝ := (G.card : ℝ) with hN
  have hN0 : 0 < N := by simp only [N]; exact_mod_cast hG.card_pos
  have h := Real.arith_mean_le_rpow_mean G (fun _ => 1 / N) f (fun _ _ => by positivity)
    (by simp only [Finset.sum_const, nsmul_eq_mul]; rw [← hN]; field_simp) hf hr
  have e1 : ∑ i ∈ G, 1 / N * f i = (1 / N) * ∑ i ∈ G, f i := by rw [Finset.mul_sum]
  have e2 : ∑ i ∈ G, 1 / N * f i ^ r = (1 / N) * ∑ i ∈ G, f i ^ r := by rw [Finset.mul_sum]
  rw [e1, e2, Real.mul_rpow (by positivity)
    (Finset.sum_nonneg (fun i hi => Real.rpow_nonneg (hf i hi) r))] at h
  have e3 : (N : ℝ) ^ (1 - 1 / r) = N * (1 / N) ^ (1 / r) := by
    rw [Real.rpow_sub hN0, Real.rpow_one, Real.div_rpow (by norm_num) hN0.le, Real.one_rpow]
    field_simp
  rw [e3]
  have := mul_le_mul_of_nonneg_left h hN0.le
  calc ∑ i ∈ G, f i = N * (1 / N * ∑ i ∈ G, f i) := by field_simp
    _ ≤ N * ((1 / N) ^ (1 / r) * (∑ i ∈ G, f i ^ r) ^ (1 / r)) := this
    _ = N * (1 / N) ^ (1 / r) * (∑ i ∈ G, f i ^ r) ^ (1 / r) := by ring

/-! ## `OPT` -/

theorem opt_attained {m n : ℕ} (hm : 0 < m) (q : ℝ) (s : Fin m → ℝ) (p : Fin n → ℝ) :
    ∃ A : Fin n → Fin m, lqNorm q (completion s p A) = optLq q s p := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact exists_eq_ciInf_of_finite

theorem completion_nonneg {m n : ℕ} (s : Fin m → ℝ) (p : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hp : ∀ j, 0 < p j) (A : Fin n → Fin m) (i : Fin m) : 0 ≤ completion s p A i := by
  unfold completion load
  exact div_nonneg (Finset.sum_nonneg (fun j _ => (hp j).le)) (hs i).le

theorem opt_pos {m n : ℕ} (hm : 0 < m) {q : ℝ} (hq : 0 < q) (s : Fin m → ℝ) (p : Fin n → ℝ)
    (hs : ∀ i, 0 < s i) (hp : ∀ j, 0 < p j) (hn : 0 < n) : 0 < optLq q s p := by
  obtain ⟨A, hA⟩ := opt_attained hm q s p
  rw [← hA]
  set j0 : Fin n := ⟨0, hn⟩
  have h := coord_le_lq hq (completion s p A) (A j0)
  have hpos : 0 < completion s p A (A j0) := by
    unfold completion load
    apply div_pos _ (hs _)
    apply Finset.sum_pos (fun j _ => hp j)
    exact ⟨j0, by simp⟩
  rw [abs_of_pos hpos] at h
  linarith

/-- `∑_j p_j ≤ m · s_max · OPT`. -/
theorem sum_le_opt {m n : ℕ} (hm : 0 < m) {q : ℝ} (hq : 0 < q) (s : Fin m → ℝ) (p : Fin n → ℝ)
    (hs : ∀ i, 0 < s i) (hp : ∀ j, 0 < p j) :
    ∑ j, p j ≤ m * (⨆ i, s i) * optLq q s p := by
  obtain ⟨A, hA⟩ := opt_attained hm q s p
  have hpart : ∑ j, p j = ∑ i, load p A i := by
    unfold load
    rw [← Finset.sum_fiberwise (s := univ) (g := A) (f := p)]
  rw [hpart]
  have hsup : ∀ i, s i ≤ ⨆ i, s i := fun i => le_ciSup (Finite.bddAbove_range s) i
  calc ∑ i, load p A i = ∑ i, completion s p A i * s i := by
        apply Finset.sum_congr rfl; intro i _
        unfold completion; field_simp [(hs i).ne']
    _ ≤ ∑ _i : Fin m, optLq q s p * (⨆ i, s i) := by
        apply Finset.sum_le_sum; intro i _
        have h1 := coord_le_lq hq (completion s p A) i
        rw [abs_of_nonneg (completion_nonneg s p hs hp A i), hA] at h1
        exact mul_le_mul h1 (hsup i) (hs i).le (le_trans (completion_nonneg s p hs hp A i) h1)
    _ = m * (⨆ i, s i) * optLq q s p := by simp; ring

/-! ## Chernoff bound for the total completion time of a set of machines -/

theorem tail_set {m n : ℕ} (hm : 0 < m) (s : Fin m → ℝ) (p : Fin n → ℝ) (x : Fin m → Fin n → ℝ)
    (hs : ∀ i, 0 < s i) (hp : ∀ j, 0 < p j) (hx : IsFracAlloc x) (U : ℝ) (hU : 0 < U)
    (hsz : ∀ i j, 0 < x i j → p j ≤ s i * U) (G : Finset (Fin m)) (μ : ℝ)
    (hμ : ∑ i ∈ G, (∑ j, x i j * p j) / s i ≤ μ) :
    ∑ ω ∈ univ.filter (fun ω : Fin n → Fin m =>
        2 * μ + 3 * U * Real.log m < ∑ i ∈ G, completion s p ω i), roundProb x ω
      ≤ 1 / (m : ℝ) ^ 3 := by
  classical
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set a : Fin m → Fin n → ℝ := fun i j => p j / (s i * U) with ha
  set g : Fin n → Fin m → ℝ := fun j k => if k ∈ G then a k j else 0 with hg
  set Z : (Fin n → Fin m) → ℝ := fun ω => ∑ j, g j (ω j) with hZ
  have hcomp : ∀ ω : Fin n → Fin m, ∑ i ∈ G, completion s p ω i = U * Z ω := by
    intro ω
    unfold completion load
    simp only [Z, g, a]
    rw [Finset.mul_sum]
    have : ∀ i ∈ G, (∑ j ∈ univ.filter (fun j => ω j = i), p j) / s i
        = ∑ j, if ω j = i then p j / s (ω j) else 0 := by
      intro i _
      rw [Finset.sum_filter, Finset.sum_div]
      apply Finset.sum_congr rfl; intro j _
      split_ifs with h
      · rw [h]
      · simp
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · have := (hs (ω j)).ne'
      field_simp
    · simp
  have hmgf : ∑ ω, roundProb x ω * Real.exp (Z ω) = ∏ j, ∑ k, x k j * Real.exp (g j k) := by
    have e1 : ∀ ω : Fin n → Fin m, roundProb x ω * Real.exp (Z ω) =
        ∏ j, (x (ω j) j * Real.exp (g j (ω j))) := by
      intro ω; unfold roundProb; simp only [Z]; rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    simp_rw [e1]
    exact sum_prod (fun j k => x k j * Real.exp (g j k))
  have hfac : ∀ j, ∑ k, x k j * Real.exp (g j k) ≤ Real.exp (2 * ∑ k, x k j * g j k) := by
    intro j
    have h1 : ∀ k, x k j * Real.exp (g j k) ≤ x k j + 2 * (x k j * g j k) := by
      intro k
      rcases lt_or_eq_of_le (hx.1 k j) with hxp | hxz
      · have hg0 : 0 ≤ g j k := by
          simp only [g]; split_ifs
          · simp only [a]; exact div_nonneg (hp j).le (mul_pos (hs k) hU).le
          · exact le_refl _
        have hg1 : g j k ≤ 1 := by
          simp only [g]; split_ifs
          · simp only [a]; rw [div_le_one (mul_pos (hs k) hU)]; exact hsz k j hxp
          · norm_num
        have := exp_le (g j k) hg0 hg1
        nlinarith
      · rw [← hxz]; simp
    calc ∑ k, x k j * Real.exp (g j k) ≤ ∑ k, (x k j + 2 * (x k j * g j k)) :=
          Finset.sum_le_sum (fun k _ => h1 k)
      _ = 1 + 2 * ∑ k, x k j * g j k := by rw [Finset.sum_add_distrib, hx.2 j, Finset.mul_sum]
      _ ≤ Real.exp (2 * ∑ k, x k j * g j k) := by
          linarith [Real.add_one_le_exp (2 * ∑ k, x k j * g j k)]
  have hmean : ∑ j, ∑ k, x k j * g j k ≤ μ / U := by
    have e2 : ∀ k, ∑ j, x k j * g j k = if k ∈ G then (∑ j, x k j * p j) / s k / U else 0 := by
      intro k; simp only [g]; split_ifs with hk
      · simp only [a]; rw [Finset.sum_div, Finset.sum_div]
        apply Finset.sum_congr rfl; intro j _
        have := (hs k).ne'; have := hU.ne'
        field_simp
      · simp
    rw [Finset.sum_comm]; simp_rw [e2]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right hμ hU.le
  set t := 2 * (μ / U) + 3 * Real.log m with ht
  have hbound : ∏ j, ∑ k, x k j * Real.exp (g j k) ≤ Real.exp (2 * (μ / U)) := by
    calc ∏ j, ∑ k, x k j * Real.exp (g j k) ≤ ∏ j, Real.exp (2 * ∑ k, x k j * g j k) := by
          apply Finset.prod_le_prod
          · intro j _
            exact Finset.sum_nonneg (fun k _ => mul_nonneg (hx.1 k j) (Real.exp_pos _).le)
          · intro j _; exact hfac j
      _ = Real.exp (2 * ∑ j, ∑ k, x k j * g j k) := by
          rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ Real.exp (2 * (μ / U)) := by
          apply Real.exp_le_exp.mpr; linarith
  calc ∑ ω ∈ univ.filter (fun ω : Fin n → Fin m =>
          2 * μ + 3 * U * Real.log m < ∑ i ∈ G, completion s p ω i), roundProb x ω
      ≤ ∑ ω ∈ univ.filter (fun ω : Fin n → Fin m =>
          2 * μ + 3 * U * Real.log m < ∑ i ∈ G, completion s p ω i),
          roundProb x ω * Real.exp (Z ω - t) := by
        apply Finset.sum_le_sum
        intro ω hω
        simp only [Finset.mem_filter] at hω
        rw [hcomp ω] at hω
        have h1 : U * t = 2 * μ + 3 * U * Real.log m := by
          simp only [t]; field_simp
        have : t < Z ω := lt_of_mul_lt_mul_left (by linarith [hω.2]) hU.le
        have : 1 ≤ Real.exp (Z ω - t) := Real.one_le_exp (by linarith)
        have := rp_nonneg hx ω
        nlinarith
    _ ≤ ∑ ω, roundProb x ω * Real.exp (Z ω - t) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro ω _ _
        exact mul_nonneg (rp_nonneg hx ω) (Real.exp_pos _).le
    _ = Real.exp (-t) * ∑ ω, roundProb x ω * Real.exp (Z ω) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ω _
        rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ Real.exp (-t) * Real.exp (2 * (μ / U)) := by
        rw [hmgf]
        exact mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = 1 / (m : ℝ) ^ 3 := by
        rw [← Real.exp_add]
        have : -t + 2 * (μ / U) = -(3 * Real.log m) := by simp only [t]; ring
        rw [this, Real.exp_neg, ← Real.log_rpow hmr, Real.exp_log (by positivity)]
        simp

end L15

end

-- ===== Solutions.Work.L15B =====
section
/-!
# Lemma 15, part B: the group argument
-/

open OnlineSelfishLB Finset

namespace L15

theorem log_le_logb (m : ℕ) (hm : 0 < m) : Real.log m ≤ Real.logb 2 m + 1 := by
  have h2 : Real.log m = Real.logb 2 m * Real.log 2 := by
    rw [Real.logb, div_mul_cancel₀]
    exact ne_of_gt (Real.log_pos (by norm_num))
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog0 : 0 ≤ Real.logb 2 m := by
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast hm
  rw [h2]; nlinarith

/-- The number of dyadic speed classes of the machines with speed in `[s₁/(cm), s₁]`. -/
theorem groups_card {m : ℕ} (hm : 0 < m) (s : Fin m → ℝ) (hs : ∀ i, 0 < s i) {c : ℝ}
    (hc : 0 < c) (Us : Finset (Fin m)) (hU : ∀ i ∈ Us, (⨆ i', s i') / (c * m) ≤ s i) :
    ((Us.image (fun i => Int.log 2 (s i))).card : ℝ) ≤
      (2 + |Real.logb 2 c|) * (Real.logb 2 m + 1) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set st := ⨆ i', s i' with hst
  have hsup : ∀ i, s i ≤ st := fun i => le_ciSup (Finite.bddAbove_range s) i
  have hst0 : 0 < st := lt_of_lt_of_le (hs ⟨0, hm⟩) (hsup _)
  set T := Int.log 2 st with hT
  have hlogm : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)
  have hRHS : 0 ≤ (2 + |Real.logb 2 c|) * (Real.logb 2 m + 1) := by positivity
  set R : ℤ := ⌈1 + Real.logb 2 (c * m)⌉ with hR
  have hsub : Us.image (fun i => Int.log 2 (s i)) ⊆ Finset.Ioc (T - R) T := by
    intro h hh
    simp only [Finset.mem_image] at hh
    obtain ⟨i, hi, rfl⟩ := hh
    simp only [Finset.mem_Ioc]
    constructor
    · -- T - log s_i < 1 + log₂ (c m)
      have h1 : ((2 : ℕ) : ℝ) ^ T ≤ st := Int.zpow_log_le_self (by norm_num) hst0
      have h2 : s i < ((2 : ℕ) : ℝ) ^ (Int.log 2 (s i) + 1) := Int.lt_zpow_succ_log_self (by norm_num) _
      push_cast at h1 h2
      have h3 := hU i hi
      rw [div_le_iff₀ (by positivity)] at h3
      have h4 : (2 : ℝ) ^ (T - (Int.log 2 (s i) + 1)) < c * m := by
        rw [zpow_sub₀ (by norm_num), div_lt_iff₀ (by positivity)]
        calc (2 : ℝ) ^ T ≤ st := h1
          _ ≤ s i * (c * m) := h3
          _ < (2 : ℝ) ^ (Int.log 2 (s i) + 1) * (c * m) :=
              mul_lt_mul_of_pos_right h2 (by positivity)
          _ = c * m * (2 : ℝ) ^ (Int.log 2 (s i) + 1) := by ring
      have h5 : ((T - (Int.log 2 (s i) + 1) : ℤ) : ℝ) < Real.logb 2 (c * m) := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_intCast]
        exact h4
      have h6 : 1 + Real.logb 2 (c * m) ≤ (R : ℝ) := Int.le_ceil _
      have h7 : ((T - Int.log 2 (s i) : ℤ) : ℝ) < R := by push_cast at h5 ⊢; linarith
      have : T - Int.log 2 (s i) < R := by exact_mod_cast h7
      omega
    · exact Int.log_mono_right (hs i) (hsup i)
  have hcard := Finset.card_le_card hsub
  rw [Int.card_Ioc] at hcard
  rcases le_or_gt R 0 with hR0 | hR0
  · have : (T - (T - R)).toNat = 0 := by omega
    rw [this] at hcard
    have : (Us.image (fun i => Int.log 2 (s i))).card = 0 := by omega
    rw [this]; simpa using hRHS
  · have e : ((T - (T - R)).toNat : ℝ) = (R : ℝ) := by
      have : (T - (T - R)).toNat = R.toNat := by congr 1; ring
      rw [this]
      have : ((R.toNat : ℤ) : ℝ) = (R : ℝ) := by rw [Int.toNat_of_nonneg hR0.le]
      exact_mod_cast this
    have hc1 : ((Us.image (fun i => Int.log 2 (s i))).card : ℝ) ≤ (R : ℝ) := by
      rw [← e]; exact_mod_cast hcard
    have h8 : (R : ℝ) < 1 + Real.logb 2 (c * m) + 1 := Int.ceil_lt_add_one _
    rw [Real.logb_mul hc.ne' hmr.ne'] at h8
    have h9 : Real.logb 2 c ≤ |Real.logb 2 c| := le_abs_self _
    have h10 : 0 ≤ |Real.logb 2 c| * Real.logb 2 m := by positivity
    nlinarith

/-- `∑_h N_h^{1-1/q} ≤ H^{1/q} (∑_h N_h)^{1-1/q}` (Jensen). -/
theorem sum_pow_le {ι : Type*} (Hs : Finset ι) (N : ι → ℝ) (hN : ∀ h ∈ Hs, 0 ≤ N h) {q : ℝ}
    (hq : 1 ≤ q) :
    ∑ h ∈ Hs, N h ^ (1 - 1 / q) ≤
      (Hs.card : ℝ) ^ (1 / q) * (∑ h ∈ Hs, N h) ^ (1 - 1 / q) := by
  rcases eq_or_lt_of_le hq with h1 | h1
  · subst h1
    simp only [div_one, sub_self, Real.rpow_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      Real.rpow_one]
    exact le_refl _
  · set θ := 1 - 1 / q with hθ
    have hq0 : 0 < q := by linarith
    have hθ0 : 0 < θ := by
      simp only [θ]
      have : 1 / q < 1 := by rw [div_lt_one hq0]; exact h1
      linarith
    have hθ1 : θ ≤ 1 := by
      have : 0 < 1 / q := by positivity
      simp only [θ]; linarith
    have hr : 1 ≤ 1 / θ := by rw [le_div_iff₀ hθ0]; linarith
    have h := pmean Hs (fun h => N h ^ θ) (fun h hh => Real.rpow_nonneg (hN h hh) _) hr
    have e1 : 1 - 1 / (1 / θ) = 1 / q := by simp only [θ]; field_simp; ring
    have e2 : ∀ h ∈ Hs, (N h ^ θ) ^ (1 / θ) = N h := by
      intro h hh
      rw [← Real.rpow_mul (hN h hh), mul_one_div_cancel hθ0.ne', Real.rpow_one]
    rw [e1, Finset.sum_congr rfl e2, one_div_one_div] at h
    exact h

end L15

end

-- ===== Solutions.Work.L15C =====
section
/-!
# Lemma 15, part C: the main statement
-/

open OnlineSelfishLB Finset

namespace L15

/-- Worst case: every outcome of positive probability has `ℓq` objective at most `c m² OPT`. -/
theorem worst {m n : ℕ} (hm : 0 < m) {q : ℝ} (hq : 1 ≤ q) {c : ℝ} (hc : 0 < c)
    (s : Fin m → ℝ) (p : Fin n → ℝ) (x : Fin m → Fin n → ℝ)
    (hs : ∀ i, 0 < s i) (hp : ∀ j, 0 < p j) (hx : IsFracAlloc x)
    (hssf : SpeedSizeFeasible c s p x (optLq q s p)) (ω : Fin n → Fin m)
    (hω : 0 < roundProb x ω) :
    lqNorm q (completion s p ω) ≤ c * (m : ℝ) ^ 2 * optLq q s p := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hq0 : 0 < q := by linarith
  set st := ⨆ i', s i' with hst
  have hsup : ∀ i, s i ≤ st := fun i => le_ciSup (Finite.bddAbove_range s) i
  have hst0 : 0 < st := lt_of_lt_of_le (hs ⟨0, hm⟩) (hsup _)
  have hOPT0 : 0 ≤ optLq q s p := by
    obtain ⟨A, hA⟩ := opt_attained hm q s p; rw [← hA]; exact lq_nonneg q _
  have hsum := sum_le_opt hm hq0 s p hs hp
  have hpos := rp_fac hx ω hω
  calc lqNorm q (completion s p ω) ≤ ∑ i, completion s p ω i :=
        lq_le_sum hq _ (completion_nonneg s p hs hp ω)
    _ ≤ ∑ i, load p ω i * (c * m / st) := by
        apply Finset.sum_le_sum; intro i _
        unfold completion
        by_cases hex : ∃ j, ω j = i
        · obtain ⟨j0, hj0⟩ := hex
          have hsi : st / (c * m) ≤ s i := by
            have := (hssf (ω j0) j0 (hpos j0)).2
            rw [hj0] at this; exact this
          have hl0 : 0 ≤ load p ω i := Finset.sum_nonneg (fun j _ => (hp j).le)
          rw [div_le_iff₀ (hs i)]
          calc load p ω i = load p ω i * (c * m / st) * (st / (c * m)) := by
                field_simp
            _ ≤ load p ω i * (c * m / st) * s i := by
                apply mul_le_mul_of_nonneg_left hsi; positivity
        · push Not at hex
          have : load p ω i = 0 := by
            unfold load
            have : univ.filter (fun j => ω j = i) = ∅ := by
              ext j; simp [hex j]
            rw [this]; simp
          rw [this]; simp
    _ = (∑ j, p j) * (c * m / st) := by
        rw [← Finset.sum_mul]
        congr 1
        unfold load
        rw [← Finset.sum_fiberwise (s := univ) (g := ω) (f := p)]
    _ ≤ (m * st * optLq q s p) * (c * m / st) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = c * (m : ℝ) ^ 2 * optLq q s p := by field_simp

/-- Deterministic part: a positive-probability outcome satisfying the per-set bounds has small
`ℓq` objective. -/
theorem good_bound {m n : ℕ} (hm : 0 < m) {q : ℝ} (hq : 1 ≤ q) {c : ℝ} (hc : 0 < c)
    (s : Fin m → ℝ) (p : Fin n → ℝ) (x : Fin m → Fin n → ℝ) (α : ℝ)
    (hs : ∀ i, 0 < s i) (hp : ∀ j, 0 < p j) (hx : IsFracAlloc x)
    (hssf : SpeedSizeFeasible c s p x (optLq q s p))
    (hα : lqNorm q (fracCompletion s p x) ≤ α * optLq q s p)
    (hOPT : 0 < optLq q s p) (ω : Fin n → Fin m) (hω : 0 < roundProb x ω)
    (Us : Finset (Fin m)) (hUs : Us = univ.filter (fun i => ∃ j, 0 < x i j))
    (hgood1 : ∀ i, completion s p ω i ≤
      2 * ((∑ j, x i j * p j) / s i) + 3 * (c * optLq q s p) * Real.log m)
    (hgood2 : ∀ h ∈ Us.image (fun i => Int.log 2 (s i)),
      ∑ i ∈ Us.filter (fun i => Int.log 2 (s i) = h), completion s p ω i ≤
        2 * ∑ i ∈ Us.filter (fun i => Int.log 2 (s i) = h), (∑ j, x i j * p j) / s i +
          3 * (c * optLq q s p) * Real.log m) :
    lqNorm q (completion s p ω) ≤
      (2 + 3 * c) * (2 + |Real.logb 2 c|) * (m : ℝ) ^ ((1 / q) * (1 - 1 / q)) *
        (Real.logb 2 m + 1) ^ (1 / q ^ 2) * max (Real.logb 2 m + 1) α * optLq q s p := by
  classical
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hq0 : 0 < q := by linarith
  set OPT := optLq q s p with hOPTdef
  set M := max (Real.logb 2 m + 1) α with hM
  have hlogm : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)
  have hM1 : 1 ≤ M := le_trans (by linarith) (le_max_left _ _)
  have hαM : α ≤ M := le_max_right _ _
  have hlnM : Real.log m ≤ M := le_trans (log_le_logb m hm) (le_max_left _ _)
  have hlog0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  set θ := 1 - 1 / q with hθ
  have hθ0 : 0 ≤ θ := by
    have : 1 / q ≤ 1 := by rw [div_le_one hq0]; exact hq
    simp only [θ]; linarith
  set B := (2 + 3 * c) * M * OPT with hB
  have hB0 : 0 < B := by positivity
  set f : Fin m → ℝ := fun i => (∑ j, x i j * p j) / s i with hf
  have hf0 : ∀ i, 0 ≤ f i := fun i =>
    div_nonneg (Finset.sum_nonneg (fun j _ => mul_nonneg (hx.1 i j) (hp j).le)) (hs i).le
  have hfα : lqNorm q f ≤ α * OPT := hα
  have hC0 : ∀ i, 0 ≤ completion s p ω i := completion_nonneg s p hs hp ω
  -- every machine
  have hCi : ∀ i, completion s p ω i ≤ B := by
    intro i
    have h1 : f i ≤ α * OPT := by
      have := coord_le_lq hq0 f i; rw [abs_of_nonneg (hf0 i)] at this; linarith
    calc completion s p ω i ≤ 2 * f i + 3 * (c * OPT) * Real.log m := hgood1 i
      _ ≤ 2 * (M * OPT) + 3 * (c * OPT) * M := by
          have : α * OPT ≤ M * OPT := mul_le_mul_of_nonneg_right hαM hOPT.le
          have : 3 * (c * OPT) * Real.log m ≤ 3 * (c * OPT) * M :=
            mul_le_mul_of_nonneg_left hlnM (by positivity)
          linarith
      _ = B := by simp only [B]; ring
  -- unused machines are empty
  have hunused : ∀ i ∉ Us, completion s p ω i = 0 := by
    intro i hi
    unfold completion load
    have : univ.filter (fun j => ω j = i) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro hj
      apply hi; rw [hUs]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j, hj ▸ rp_fac hx ω hω j⟩
    rw [this]; simp
  set Hs := Us.image (fun i => Int.log 2 (s i)) with hHs
  set grp : ℤ → Finset (Fin m) := fun h => Us.filter (fun i => Int.log 2 (s i) = h) with hgrp
  -- each group
  have hG : ∀ h ∈ Hs, ∑ i ∈ grp h, completion s p ω i ^ q ≤
      B ^ q * ((grp h).card : ℝ) ^ θ := by
    intro h hh
    set N : ℝ := ((grp h).card : ℝ) with hN
    have hN1 : 1 ≤ N := by
      simp only [Hs, Finset.mem_image] at hh
      obtain ⟨i, hi, rfl⟩ := hh
      have : i ∈ grp (Int.log 2 (s i)) := by
        simp [grp, hi]
      simp only [N]; exact_mod_cast Finset.card_pos.mpr ⟨i, this⟩
    have hNθ : 1 ≤ N ^ θ := Real.one_le_rpow hN1 hθ0
    have hsumf : ∑ i ∈ grp h, f i ≤ N ^ θ * (α * OPT) := by
      have h1 := pmean (grp h) f (fun i _ => hf0 i) hq
      have h2 : (∑ i ∈ grp h, f i ^ q) ^ (1 / q) ≤ lqNorm q f := by
        unfold lqNorm
        apply Real.rpow_le_rpow (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hf0 i) q))
          _ (by positivity)
        calc ∑ i ∈ grp h, f i ^ q ≤ ∑ i, f i ^ q :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun i _ _ => Real.rpow_nonneg (hf0 i) q)
          _ = ∑ i, |f i| ^ q := by
              apply Finset.sum_congr rfl; intro i _; rw [abs_of_nonneg (hf0 i)]
      calc ∑ i ∈ grp h, f i ≤ N ^ θ * (∑ i ∈ grp h, f i ^ q) ^ (1 / q) := h1
        _ ≤ N ^ θ * (α * OPT) :=
            mul_le_mul_of_nonneg_left (le_trans h2 hfα) (by positivity)
    have hsumC : ∑ i ∈ grp h, completion s p ω i ≤ N ^ θ * B := by
      calc ∑ i ∈ grp h, completion s p ω i ≤
            2 * ∑ i ∈ grp h, f i + 3 * (c * OPT) * Real.log m := hgood2 h hh
        _ ≤ 2 * (N ^ θ * (M * OPT)) + 3 * (c * OPT) * (N ^ θ * M) := by
            have : α * OPT ≤ M * OPT := mul_le_mul_of_nonneg_right hαM hOPT.le
            have : N ^ θ * (α * OPT) ≤ N ^ θ * (M * OPT) :=
              mul_le_mul_of_nonneg_left this (by positivity)
            have : Real.log m ≤ N ^ θ * M := by nlinarith
            have : 3 * (c * OPT) * Real.log m ≤ 3 * (c * OPT) * (N ^ θ * M) :=
              mul_le_mul_of_nonneg_left this (by positivity)
            linarith
        _ = N ^ θ * B := by simp only [B]; ring
    calc ∑ i ∈ grp h, completion s p ω i ^ q ≤ ∑ i ∈ grp h, B ^ (q - 1) * completion s p ω i :=
          Finset.sum_le_sum (fun i _ => rpow_le_mul hq (hC0 i) (hCi i))
      _ = B ^ (q - 1) * ∑ i ∈ grp h, completion s p ω i := by rw [Finset.mul_sum]
      _ ≤ B ^ (q - 1) * (N ^ θ * B) := mul_le_mul_of_nonneg_left hsumC (by positivity)
      _ = B ^ q * N ^ θ := by
          rw [Real.rpow_sub_one hB0.ne']; field_simp
  -- total
  have e1 : ∑ i, |completion s p ω i| ^ q = ∑ i ∈ Us, completion s p ω i ^ q := by
    rw [← Finset.sum_subset (Finset.subset_univ Us)
      (fun i _ hi => by rw [hunused i hi, abs_zero, Real.zero_rpow hq0.ne'])]
    apply Finset.sum_congr rfl; intro i _; rw [abs_of_nonneg (hC0 i)]
  have hsplit : ∑ i, |completion s p ω i| ^ q =
      ∑ h ∈ Hs, ∑ i ∈ grp h, completion s p ω i ^ q := by
    rw [e1]
    exact (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi)
      (fun i => completion s p ω i ^ q)).symm
  have hcardsum : ∑ h ∈ Hs, ((grp h).card : ℝ) ≤ m := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun i => Int.log 2 (s i)) (s := Us)
      (t := Hs) (fun i hi => Finset.mem_image_of_mem _ hi)
    have hU : (Us.card : ℝ) ≤ m := by
      have := Finset.card_le_univ Us
      simp only [Fintype.card_fin] at this
      exact_mod_cast this
    rw [h1] at hU; push_cast at hU; exact hU
  have hH := groups_card hm s hs hc Us (by
    intro i hi
    rw [hUs] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨j, hj⟩ := hi
    exact (hssf i j hj).2)
  set H : ℝ := (Hs.card : ℝ) with hHdef
  have htot : ∑ i, |completion s p ω i| ^ q ≤ B ^ q * (H ^ (1 / q) * (m : ℝ) ^ θ) := by
    rw [hsplit]
    calc _ ≤ ∑ h ∈ Hs, B ^ q * ((grp h).card : ℝ) ^ θ := Finset.sum_le_sum hG
      _ = B ^ q * ∑ h ∈ Hs, ((grp h).card : ℝ) ^ θ := by rw [Finset.mul_sum]
      _ ≤ B ^ q * (H ^ (1 / q) * (∑ h ∈ Hs, ((grp h).card : ℝ)) ^ θ) :=
          mul_le_mul_of_nonneg_left (sum_pow_le Hs _ (fun h _ => by positivity) hq)
            (by positivity)
      _ ≤ B ^ q * (H ^ (1 / q) * (m : ℝ) ^ θ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow (Finset.sum_nonneg (fun h _ => by positivity)) hcardsum hθ0
  have hfin : lqNorm q (completion s p ω) ≤
      B * H ^ (1 / q ^ 2) * (m : ℝ) ^ ((1 / q) * (1 - 1 / q)) := by
    unfold lqNorm
    calc (∑ i, |completion s p ω i| ^ q) ^ (1 / q) ≤
          (B ^ q * (H ^ (1 / q) * (m : ℝ) ^ θ)) ^ (1 / q) :=
          Real.rpow_le_rpow (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) q))
            htot (by positivity)
      _ = B * H ^ (1 / q ^ 2) * (m : ℝ) ^ ((1 / q) * (1 - 1 / q)) := by
          have hH0 : 0 ≤ H := by positivity
          rw [Real.mul_rpow (x := B ^ q) (y := H ^ (1 / q) * (m : ℝ) ^ θ) (by positivity)
              (by positivity),
            Real.mul_rpow (x := H ^ (1 / q)) (y := (m : ℝ) ^ θ) (by positivity) (by positivity),
            ← Real.rpow_mul (x := B) hB0.le, ← Real.rpow_mul (x := H) hH0,
            ← Real.rpow_mul (x := (m : ℝ)) hmr.le, mul_one_div_cancel hq0.ne', Real.rpow_one]
          have e2 : 1 / q * (1 / q) = 1 / q ^ 2 := by field_simp
          have e3 : θ * (1 / q) = 1 / q * (1 - 1 / q) := by simp only [θ]; ring
          rw [e2, e3]; ring
  have hq2 : 0 < 1 / q ^ 2 := by positivity
  have hq21 : 1 / q ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hCg : 1 ≤ 2 + |Real.logb 2 c| := by linarith [abs_nonneg (Real.logb 2 c)]
  have hHb : H ^ (1 / q ^ 2) ≤ (2 + |Real.logb 2 c|) * (Real.logb 2 m + 1) ^ (1 / q ^ 2) := by
    calc H ^ (1 / q ^ 2) ≤ ((2 + |Real.logb 2 c|) * (Real.logb 2 m + 1)) ^ (1 / q ^ 2) :=
          Real.rpow_le_rpow (by positivity) hH hq2.le
      _ = (2 + |Real.logb 2 c|) ^ (1 / q ^ 2) * (Real.logb 2 m + 1) ^ (1 / q ^ 2) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (2 + |Real.logb 2 c|) * (Real.logb 2 m + 1) ^ (1 / q ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc (2 + |Real.logb 2 c|) ^ (1 / q ^ 2) ≤ (2 + |Real.logb 2 c|) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hCg hq21
            _ = _ := Real.rpow_one _
  calc lqNorm q (completion s p ω) ≤ B * H ^ (1 / q ^ 2) * (m : ℝ) ^ ((1 / q) * (1 - 1 / q)) :=
        hfin
    _ ≤ B * ((2 + |Real.logb 2 c|) * (Real.logb 2 m + 1) ^ (1 / q ^ 2)) *
          (m : ℝ) ^ ((1 / q) * (1 - 1 / q)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hHb hB0.le
    _ = _ := by simp only [B]; ring

end L15

end

-- ===== Solutions.Work.L15D =====
section
open OnlineSelfishLB Finset

namespace L15

theorem main :
    ∀ q : ℝ, 1 ≤ q → ∀ c : ℝ, 0 < c → ∃ C C' D : ℝ, 0 < C ∧ 0 < C' ∧ 0 < D ∧
      ∀ (m n : ℕ), 0 < m → ∀ (s : Fin m → ℝ) (p : Fin n → ℝ) (x : Fin m → Fin n → ℝ) (α : ℝ),
        (∀ i, 0 < s i) → (∀ j, 0 < p j) → IsFracAlloc x →
        SpeedSizeFeasible c s p x (optLq q s p) →
        lqNorm q (fracCompletion s p x) ≤ α * optLq q s p →
          1 - D / (m : ℝ) ^ 2 ≤
              roundProbEvent x (fun ω => lqNorm q (completion s p ω) ≤
                C * (m : ℝ) ^ ((1 / q) * (1 - 1 / q)) * (Real.logb 2 m + 1) ^ (1 / q ^ 2) *
                  max (Real.logb 2 m + 1) α * optLq q s p) ∧
            ∀ ω : Fin n → Fin m, 0 < roundProb x ω →
              lqNorm q (completion s p ω) ≤ C' * (m : ℝ) ^ 2 * optLq q s p := by
  intro q hq c hc
  refine ⟨(2 + 3 * c) * (2 + |Real.logb 2 c|), c, 2, by positivity, hc, by norm_num, ?_⟩
  intro m n hm s p x α hs hp hx hssf hα
  classical
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hq0 : 0 < q := by linarith
  refine ⟨?_, fun ω hω => worst hm hq hc s p x hs hp hx hssf ω hω⟩
  set Cst := (2 + 3 * c) * (2 + |Real.logb 2 c|) with hCst
  set bound : (Fin n → Fin m) → Prop := fun ω => lqNorm q (completion s p ω) ≤
      Cst * (m : ℝ) ^ ((1 / q) * (1 - 1 / q)) * (Real.logb 2 m + 1) ^ (1 / q ^ 2) *
        max (Real.logb 2 m + 1) α * optLq q s p with hbound
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hz : ∀ ω : Fin 0 → Fin m, lqNorm q (completion s p ω) = 0 := by
      intro ω
      unfold lqNorm completion load
      simp [Real.zero_rpow hq0.ne', Real.zero_rpow (inv_pos.mpr hq0).ne']
    have hopt : optLq q s p = 0 := by
      obtain ⟨A, hA⟩ := opt_attained hm q s p
      rw [← hA, hz]
    have : roundProbEvent x bound = 1 := by
      unfold roundProbEvent
      rw [Finset.filter_true_of_mem]
      · exact rp_sum hx
      · intro ω _; simp only [bound]; rw [hz ω, hopt]; simp
    rw [this]
    have : 0 ≤ 2 / (m : ℝ) ^ 2 := by positivity
    linarith
  have hOPT := opt_pos hm hq0 s p hs hp hn
  set OPT := optLq q s p with hOPTdef
  set U := c * OPT with hU
  have hUpos : 0 < U := mul_pos hc hOPT
  have hsz : ∀ i j, 0 < x i j → p j ≤ s i * U := by
    intro i j h
    have := (hssf i j h).1
    simp only [U]; linarith
  set f : Fin m → ℝ := fun i => (∑ j, x i j * p j) / s i with hf
  set Us := univ.filter (fun i : Fin m => ∃ j, 0 < x i j) with hUs
  set Hs := Us.image (fun i => Int.log 2 (s i)) with hHs
  set grp : ℤ → Finset (Fin m) := fun h => Us.filter (fun i => Int.log 2 (s i) = h) with hgrp
  set 𝒢 : Finset (Finset (Fin m)) :=
    (univ.image (fun i : Fin m => ({i} : Finset (Fin m)))) ∪ Hs.image grp with h𝒢
  set good : (Fin n → Fin m) → Prop := fun ω => ∀ G ∈ 𝒢,
      ∑ i ∈ G, completion s p ω i ≤ 2 * ∑ i ∈ G, f i + 3 * U * Real.log m with hgood
  -- good ∧ positive ⇒ bound
  have himp : ∀ ω, 0 < roundProb x ω → good ω → bound ω := by
    intro ω hω hg
    apply good_bound hm hq hc s p x α hs hp hx hssf hα hOPT ω hω Us rfl
    · intro i
      have := hg {i} (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      simpa using this
    · intro h hh
      exact hg (grp h) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hh))
  -- probability of the bad event
  have hcard𝒢 : (𝒢.card : ℝ) ≤ 2 * m := by
    have h1 : 𝒢.card ≤ m + m := by
      calc 𝒢.card ≤ (univ.image (fun i : Fin m => ({i} : Finset (Fin m)))).card +
            (Hs.image grp).card := Finset.card_union_le _ _
        _ ≤ (univ : Finset (Fin m)).card + Hs.card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ m + m := by
            apply Nat.add_le_add (by simp)
            calc Hs.card ≤ Us.card := Finset.card_image_le
              _ ≤ (univ : Finset (Fin m)).card := Finset.card_le_univ _
              _ = m := by simp
    have : ((m + m : ℕ) : ℝ) = 2 * m := by push_cast; ring
    rw [← this]; exact_mod_cast h1
  have hbad : ∑ ω ∈ univ.filter (fun ω => ¬ good ω), roundProb x ω ≤ 2 / (m : ℝ) ^ 2 := by
    have hsub : univ.filter (fun ω => ¬ good ω) ⊆ 𝒢.biUnion (fun G => univ.filter
        (fun ω : Fin n → Fin m => 2 * ∑ i ∈ G, f i + 3 * U * Real.log m <
          ∑ i ∈ G, completion s p ω i)) := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, good] at hω
      push Not at hω
      obtain ⟨G, hG, hlt⟩ := hω
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨G, hG, hlt⟩
    calc ∑ ω ∈ univ.filter (fun ω => ¬ good ω), roundProb x ω
        ≤ ∑ ω ∈ 𝒢.biUnion (fun G => univ.filter
            (fun ω : Fin n → Fin m => 2 * ∑ i ∈ G, f i + 3 * U * Real.log m <
              ∑ i ∈ G, completion s p ω i)), roundProb x ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => rp_nonneg hx ω)
      _ ≤ ∑ G ∈ 𝒢, ∑ ω ∈ univ.filter
            (fun ω : Fin n → Fin m => 2 * ∑ i ∈ G, f i + 3 * U * Real.log m <
              ∑ i ∈ G, completion s p ω i), roundProb x ω :=
          sum_biUnion_le _ _ _ (fun ω => rp_nonneg hx ω)
      _ ≤ ∑ _G ∈ 𝒢, 1 / (m : ℝ) ^ 3 := by
          apply Finset.sum_le_sum; intro G _
          exact tail_set hm s p x hs hp hx U hUpos hsz G _ (le_refl _)
      _ = (𝒢.card : ℝ) * (1 / (m : ℝ) ^ 3) := by simp
      _ ≤ (2 * m) * (1 / (m : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hcard𝒢 (by positivity)
      _ = 2 / (m : ℝ) ^ 2 := by field_simp
  -- conclude
  have hnb : ∑ ω ∈ univ.filter (fun ω => ¬ bound ω), roundProb x ω ≤
      ∑ ω ∈ univ.filter (fun ω => ¬ good ω), roundProb x ω := by
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro ω _
    by_cases hb : bound ω
    · simp only [hb, not_true_eq_false, if_false]
      split_ifs
      · exact le_refl _
      · exact rp_nonneg hx ω
    · simp only [hb, not_false_eq_true, if_true]
      rcases lt_or_eq_of_le (rp_nonneg hx ω) with hpos | hz
      · have : ¬ good ω := fun hg => hb (himp ω hpos hg)
        simp [this]
      · rw [← hz]; split_ifs <;> simp
  have hsplit := Finset.sum_filter_add_sum_filter_not univ bound (roundProb x)
  rw [rp_sum hx] at hsplit
  unfold roundProbEvent
  linarith

end L15

theorem solution :
    ∀ q : ℝ, 1 ≤ q → ∀ c : ℝ, 0 < c → ∃ C C' D : ℝ, 0 < C ∧ 0 < C' ∧ 0 < D ∧
      ∀ (m n : ℕ), 0 < m → ∀ (s : Fin m → ℝ) (p : Fin n → ℝ) (x : Fin m → Fin n → ℝ) (α : ℝ),
        (∀ i, 0 < s i) → (∀ j, 0 < p j) → IsFracAlloc x →
        SpeedSizeFeasible c s p x (optLq q s p) →
        lqNorm q (fracCompletion s p x) ≤ α * optLq q s p →
          1 - D / (m : ℝ) ^ 2 ≤
              roundProbEvent x (fun ω => lqNorm q (completion s p ω) ≤
                C * (m : ℝ) ^ ((1 / q) * (1 - 1 / q)) * (Real.logb 2 m + 1) ^ (1 / q ^ 2) *
                  max (Real.logb 2 m + 1) α * optLq q s p) ∧
            ∀ ω : Fin n → Fin m, 0 < roundProb x ω →
              lqNorm q (completion s p ω) ≤ C' * (m : ℝ) ^ 2 * optLq q s p :=
  L15.main

end

