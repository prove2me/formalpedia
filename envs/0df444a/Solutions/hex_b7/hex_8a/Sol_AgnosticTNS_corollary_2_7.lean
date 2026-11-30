-- Prove2me | solution 1 for AgnosticTNS.corollary_2_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:40:45.330075+00:00
-- url     : https://prove2.me/submissions/0eac8491-0096-4029-ad17-706eaab043dd

import Mathlib
import Definitions.hex_1b.hex_43.Def_AgnosticTNS_NormTomography
import Definitions.hex_1a.hex_ba.Def_AgnosticTNS_ptrace
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
set_option linter.unusedSectionVars false

section C27prob

open Classical
open MeasureTheory ProbabilityTheory

namespace AgnosticTNS.Aux.C27

/-- product Bernoulli weight -/
noncomputable def wt {m : ℕ} (p : ℝ) (b : Fin m → Bool) : ℝ := ∏ k, (if b k then p else 1 - p)

/-- number of successes -/
noncomputable def cnt {m : ℕ} (b : Fin m → Bool) : ℕ := (Finset.univ.filter fun k => b k = true).card

lemma cnt_eq_sum {m : ℕ} (b : Fin m → Bool) :
    (cnt b : ℝ) = ∑ k, (if b k then (1 : ℝ) else 0) := by
  unfold cnt
  rw [Finset.card_filter]; push_cast; rfl

lemma prod_bool_sum {m : ℕ} {R : Type*} [CommSemiring R] (f : Fin m → Bool → R) :
    ∑ b : Fin m → Bool, ∏ k, f k (b k) = ∏ k, (f k true + f k false) := by
  rw [← Fintype.prod_sum]
  congr 1; funext k
  rw [Fintype.sum_bool]

lemma wt_nonneg {m : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Fin m → Bool) : 0 ≤ wt p b :=
  Finset.prod_nonneg fun k _ => by split_ifs <;> linarith

lemma sum_wt_pow {m : ℕ} (p x : ℝ) :
    ∑ b : Fin m → Bool, wt p b * x ^ cnt b = (1 - p + p * x) ^ m := by
  have : ∀ b : Fin m → Bool, wt p b * x ^ cnt b = ∏ k, (if b k then p * x else 1 - p) := by
    intro b
    have hx : ∏ k, (if b k = true then x else 1) = x ^ cnt b := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]; rfl
    unfold wt
    rw [← hx, ← Finset.prod_mul_distrib]
    congr 1; funext k; split_ifs <;> simp [mul_comm]
  simp_rw [this]
  refine (prod_bool_sum (fun k β => if β = true then p * x else 1 - p)).trans ?_
  simp only [if_true, Bool.false_eq_true, if_false, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  ring_nf

lemma sum_wt {m : ℕ} (p : ℝ) : ∑ b : Fin m → Bool, wt p b = 1 := by
  have := sum_wt_pow (m := m) p 1
  simpa using this

lemma sum_wt_exp {m : ℕ} (p t : ℝ) :
    ∑ b : Fin m → Bool, wt p b * Real.exp (t * ((cnt b : ℝ) - m * p)) =
      ((1 - p) * Real.exp (-(t * p)) + p * Real.exp (t * (1 - p))) ^ m := by
  have h : ∀ b : Fin m → Bool, Real.exp (t * ((cnt b : ℝ) - m * p)) =
      Real.exp t ^ cnt b * Real.exp (-(t * p)) ^ m := by
    intro b
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  simp_rw [h, ← mul_assoc, ← Finset.sum_mul, sum_wt_pow, ← mul_pow]
  congr 1
  have he : Real.exp t * Real.exp (-(t * p)) = Real.exp (t * (1 - p)) := by
    rw [← Real.exp_add]; ring_nf
  linear_combination p * he

/-- lower tail, Chernoff style -/
lemma tail_lt_le {m : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (N : ℕ) :
    ∑ b : Fin m → Bool, (if cnt b < N then wt p b else 0) ≤
      2 ^ N * Real.exp (-(p * m / 2)) := by
  calc ∑ b : Fin m → Bool, (if cnt b < N then wt p b else 0)
      ≤ ∑ b : Fin m → Bool, 2 ^ N * (wt p b * (1 / 2 : ℝ) ^ cnt b) := by
        apply Finset.sum_le_sum; intro b _
        have hw := wt_nonneg (m := m) h0 h1 b
        split_ifs with h
        · have : (1 : ℝ) ≤ 2 ^ N * (1 / 2) ^ cnt b := by
            rw [div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity), one_mul]
            exact pow_le_pow_right₀ (by norm_num) h.le
          nlinarith
        · positivity
    _ = 2 ^ N * (1 - p / 2) ^ m := by
        rw [← Finset.mul_sum, sum_wt_pow]; ring_nf
    _ ≤ 2 ^ N * Real.exp (-(p * m / 2)) := by
        gcongr
        have hb : 0 ≤ 1 - p / 2 := by linarith
        calc (1 - p / 2) ^ m ≤ Real.exp (-(p / 2)) ^ m := by
              gcongr
              have := Real.add_one_le_exp (-(p / 2)); linarith
          _ = Real.exp (-(p * m / 2)) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- the Bernoulli measure on `Bool` -/
noncomputable def bern (p : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - p) • Measure.dirac false + ENNReal.ofReal p • Measure.dirac true

lemma bern_prob {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (bern p) := by
  constructor
  simp only [bern, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) h0]; simp

lemma integral_bern {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Bool → ℝ) :
    ∫ x, f x ∂(bern p) = (1 - p) * f false + p * f true := by
  have := bern_prob h0 h1
  rw [integral_fintype Integrable.of_finite]
  simp [bern, Measure.real, ENNReal.toReal_ofReal, h0, sub_nonneg.2 h1]
  ring

/-- Hoeffding's lemma for a Bernoulli variable -/
lemma hoeffding_scalar {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (t : ℝ) :
    (1 - p) * Real.exp (-(t * p)) + p * Real.exp (t * (1 - p)) ≤ Real.exp (t ^ 2 / 8) := by
  have := bern_prob h0 h1
  let X : Bool → ℝ := fun x => if x then 1 else 0
  have hb : ∀ᵐ ω ∂(bern p), X ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards with ω; cases ω <;> simp [X]
  have hS := hasSubgaussianMGF_of_mem_Icc (μ := bern p) (X := X)
    (Measurable.of_discrete.aemeasurable) hb
  have hm := hS.mgf_le t
  have hE : ∫ x, X x ∂(bern p) = p := by rw [integral_bern h0 h1]; simp [X]
  have hmgf : mgf (fun ω => X ω - ∫ x, X x ∂(bern p)) (bern p) t =
      (1 - p) * Real.exp (-(t * p)) + p * Real.exp (t * (1 - p)) := by
    rw [hE, mgf, integral_bern h0 h1]; simp [X]
  rw [hmgf] at hm
  refine hm.trans (le_of_eq ?_)
  congr 1
  simp only [sub_zero, nnnorm_one, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat]
  ring

/-- Hoeffding upper tail -/
lemma tail_upper {m : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    ∑ b : Fin m → Bool, (if (m : ℝ) * s ≤ (cnt b : ℝ) - m * p then wt p b else 0) ≤
      Real.exp (-(2 * m * s ^ 2)) := by
  set t := 4 * s
  calc ∑ b : Fin m → Bool, (if (m : ℝ) * s ≤ (cnt b : ℝ) - m * p then wt p b else 0)
      ≤ ∑ b : Fin m → Bool, Real.exp (-(t * (m * s))) *
          (wt p b * Real.exp (t * ((cnt b : ℝ) - m * p))) := by
        apply Finset.sum_le_sum; intro b _
        have hw := wt_nonneg (m := m) h0 h1 b
        split_ifs with h
        · rw [← mul_assoc, mul_comm _ (wt p b), mul_assoc, ← Real.exp_add]
          have : 0 ≤ -(t * (m * s)) + t * ((cnt b : ℝ) - m * p) := by
            have : 0 ≤ t := by positivity
            nlinarith
          have := Real.one_le_exp this
          nlinarith
        · positivity
    _ = Real.exp (-(t * (m * s))) *
          ((1 - p) * Real.exp (-(t * p)) + p * Real.exp (t * (1 - p))) ^ m := by
        rw [← Finset.mul_sum, sum_wt_exp]
    _ ≤ Real.exp (-(t * (m * s))) * Real.exp (t ^ 2 / 8) ^ m := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply pow_le_pow_left₀ _ (hoeffding_scalar h0 h1 t)
        have := Real.exp_pos (-(t * p)); have := Real.exp_pos (t * (1 - p))
        nlinarith
    _ = Real.exp (-(2 * m * s ^ 2)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

/-- Hoeffding lower tail -/
lemma tail_lower {m : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    ∑ b : Fin m → Bool, (if (m : ℝ) * s ≤ m * p - (cnt b : ℝ) then wt p b else 0) ≤
      Real.exp (-(2 * m * s ^ 2)) := by
  set t := -(4 * s)
  calc ∑ b : Fin m → Bool, (if (m : ℝ) * s ≤ m * p - (cnt b : ℝ) then wt p b else 0)
      ≤ ∑ b : Fin m → Bool, Real.exp (t * (m * s)) *
          (wt p b * Real.exp (t * ((cnt b : ℝ) - m * p))) := by
        apply Finset.sum_le_sum; intro b _
        have hw := wt_nonneg (m := m) h0 h1 b
        split_ifs with h
        · rw [← mul_assoc, mul_comm _ (wt p b), mul_assoc, ← Real.exp_add]
          have : 0 ≤ t * (m * s) + t * ((cnt b : ℝ) - m * p) := by
            have : 0 ≤ 4 * s := by positivity
            simp only [t]; nlinarith
          have := Real.one_le_exp this
          nlinarith
        · positivity
    _ = Real.exp (t * (m * s)) *
          ((1 - p) * Real.exp (-(t * p)) + p * Real.exp (t * (1 - p))) ^ m := by
        rw [← Finset.mul_sum, sum_wt_exp]
    _ ≤ Real.exp (t * (m * s)) * Real.exp (t ^ 2 / 8) ^ m := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply pow_le_pow_left₀ _ (hoeffding_scalar h0 h1 t)
        have := Real.exp_pos (-(t * p)); have := Real.exp_pos (t * (1 - p))
        nlinarith
    _ = Real.exp (-(2 * m * s ^ 2)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; simp only [t]; ring

/-- two-sided deviation of the empirical frequency -/
lemma tail_dev {m : ℕ} (hm : 0 < m) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    ∑ b : Fin m → Bool, (if s < |(cnt b : ℝ) / m - p| then wt p b else 0) ≤
      2 * Real.exp (-(2 * m * s ^ 2)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  calc ∑ b : Fin m → Bool, (if s < |(cnt b : ℝ) / m - p| then wt p b else 0)
      ≤ ∑ b : Fin m → Bool, ((if (m : ℝ) * s ≤ (cnt b : ℝ) - m * p then wt p b else 0) +
          (if (m : ℝ) * s ≤ m * p - (cnt b : ℝ) then wt p b else 0)) := by
        apply Finset.sum_le_sum; intro b _
        have hw := wt_nonneg (m := m) h0 h1 b
        by_cases h : s < |(cnt b : ℝ) / m - p|
        · rw [if_pos h]
          rcases lt_abs.1 h with h' | h'
          · have : (m : ℝ) * s ≤ (cnt b : ℝ) - m * p := by
              have := (lt_sub_iff_add_lt.1 h'); rw [lt_div_iff₀ hmR] at this; nlinarith
            rw [if_pos this]; split_ifs <;> linarith
          · have : (m : ℝ) * s ≤ m * p - (cnt b : ℝ) := by
              have h2 : (cnt b : ℝ) / m < p - s := by linarith
              rw [div_lt_iff₀ hmR] at h2; nlinarith
            rw [if_pos this]; split_ifs <;> linarith
        · rw [if_neg h]; split_ifs <;> linarith
    _ ≤ 2 * Real.exp (-(2 * m * s ^ 2)) := by
        rw [Finset.sum_add_distrib, two_mul]
        exact add_le_add (tail_upper h0 h1 hs) (tail_lower h0 h1 hs)

end AgnosticTNS.Aux.C27

end C27prob

section C27mat

open Matrix Classical
open scoped ComplexOrder

namespace AgnosticTNS.Aux.C27

section tens
variable {X : Type} [Fintype X]

/-- tensor product of matrices indexed by copies -/
def tens {ι : Type} [Fintype ι] (C : ι → Matrix X X ℂ) : Matrix (ι → X) (ι → X) ℂ :=
  Matrix.of fun x y => ∏ k, C k (x k) (y k)

lemma tens_apply {ι : Type} [Fintype ι] (C : ι → Matrix X X ℂ) (x y : ι → X) :
    tens C x y = ∏ k, C k (x k) (y k) := rfl

lemma tens_mul {ι : Type} [Fintype ι] [DecidableEq ι] (C D : ι → Matrix X X ℂ) :
    tens C * tens D = tens (fun k => C k * D k) := by
  ext x z
  simp only [tens, mul_apply, of_apply]
  rw [Fintype.prod_sum]
  congr 1; funext y
  rw [← Finset.prod_mul_distrib]

lemma tens_conjTranspose {ι : Type} [Fintype ι] (C : ι → Matrix X X ℂ) :
    (tens C)ᴴ = tens (fun k => (C k)ᴴ) := by
  ext x y
  simp only [tens, conjTranspose_apply, of_apply]
  rw [star_prod]

lemma trace_tens {ι : Type} [Fintype ι] [DecidableEq ι] (C : ι → Matrix X X ℂ) :
    (tens C).trace = ∏ k, (C k).trace := by
  simp only [trace, tens, of_apply, diag]
  rw [Fintype.prod_sum]

lemma tens_one {ι : Type} [Fintype ι] [DecidableEq ι] [DecidableEq X] :
    tens (fun _ : ι => (1 : Matrix X X ℂ)) = 1 := by
  ext x y
  simp only [tens, of_apply, one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

lemma tensorPow_eq_tens {N : ℕ} (ρ : Matrix X X ℂ) :
    ShadowTomography.UpperBound.tensorPow ρ N = tens (fun _ : Fin N => ρ) := rfl

lemma tens_smul_const {N : ℕ} (c : ℂ) (ρ : Matrix X X ℂ) :
    tens (fun _ : Fin N => c • ρ) = c ^ N • tens (fun _ : Fin N => ρ) := by
  ext x y
  simp [tens, Finset.prod_mul_distrib]

lemma tens_psd {ι : Type} [Fintype ι] [DecidableEq ι] [DecidableEq X] {ρ : Matrix X X ℂ} (hρ : ρ.PosSemidef) :
    (tens (fun _ : ι => ρ)).PosSemidef := by
  open scoped MatrixOrder in
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  have : tens (fun _ : ι => ρ) = (tens (fun _ : ι => B))ᴴ * tens (fun _ : ι => B) := by
    rw [tens_conjTranspose, tens_mul]; congr; funext k; rw [hB]; rfl
  rw [this]; exact posSemidef_conjTranspose_mul_self _

end tens

section join
variable {n d : ℕ} (A : Finset (Fin n))

/-- glue a configuration of `A` and one of its complement -/
def join (a : ↥A → Fin d) (z : {i // i ∉ A} → Fin d) : Fin n → Fin d :=
  fun i => if h : i ∈ A then a ⟨i, h⟩ else z ⟨i, h⟩

lemma join_restrict (x : Fin n → Fin d) :
    join A (fun a => x a.1) (fun z => x z.1) = x := by
  funext i; unfold join; split_ifs <;> rfl

/-- split a configuration into its `A` part and its complement part -/
def splitE : (Fin n → Fin d) ≃ (↥A → Fin d) × ({i // i ∉ A} → Fin d) where
  toFun x := (fun a => x a.1, fun z => x z.1)
  invFun p := join A p.1 p.2
  left_inv x := join_restrict A x
  right_inv p := by
    obtain ⟨a, z⟩ := p
    ext i
    · simp [join, i.2]
    · simp [join, i.2]

lemma ptrace_eq (Xm : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (a b : ↥A → Fin d) :
    ptrace A Xm a b = ∑ z : {i // i ∉ A} → Fin d, Xm (join A a z) (join A b z) := by
  unfold ptrace
  simp only [of_apply]
  -- reindex both sums by splitE
  rw [← (splitE A).symm.sum_comp]
  simp_rw [← (splitE A).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · apply Finset.sum_congr rfl; intro z _
    rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single z]
      · rw [if_pos]; · rfl
        refine ⟨fun i => ?_, fun i => ?_, fun i hi => ?_⟩
        · simp [splitE, join, i.2]
        · simp [splitE, join, i.2]
        · simp [splitE, join, hi]
      · intro z' _ hz'
        rw [if_neg]; intro h
        apply hz'; funext i
        have := h.2.2 i.1 i.2
        simpa [splitE, join, i.2] using this.symm
      · simp
    · intro b' _ hb'
      apply Finset.sum_eq_zero; intro z' _
      rw [if_neg]; intro h
      apply hb'; funext i
      have := h.2.1 i
      simpa [splitE, join, i.2] using this
    · simp
  · intro a' _ ha'
    apply Finset.sum_eq_zero; intro z _
    apply Finset.sum_eq_zero; intro q _
    rw [if_neg]; intro h
    apply ha'; funext i
    have := h.1 i
    simpa [splitE, join, i.2] using this
  · simp

lemma ptrace_eq_sum (Xm : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    ptrace A Xm = ∑ z : {i // i ∉ A} → Fin d,
      Xm.submatrix (fun a => join A a z) (fun a => join A a z) := by
  ext a b
  rw [ptrace_eq, Matrix.sum_apply]; rfl

lemma ptrace_psd {Xm : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ} (h : Xm.PosSemidef) :
    (ptrace A Xm).PosSemidef := by
  rw [ptrace_eq_sum]
  exact posSemidef_sum _ fun z _ => h.submatrix _

lemma trace_ptrace (Xm : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    (ptrace A Xm).trace = Xm.trace := by
  simp only [trace, diag, ptrace_eq]
  rw [← Fintype.sum_prod_type', ← (splitE A).symm.sum_comp]
  rfl

end join

section select
variable {n d m N : ℕ} (A : Finset (Fin n)) (s : Fin N ↪ Fin m)

/-- the non-selected copies -/
abbrev Rest := {k : Fin m // ∀ j, s j ≠ k}

noncomputable instance : Fintype (Rest s) := by unfold Rest; infer_instance

/-- reorganise the copies: selected `A`-parts, selected complement parts, the rest -/
noncomputable def selE : (Fin m → Fin n → Fin d) ≃
    (Fin N → ↥A → Fin d) × ((Fin N → {i // i ∉ A} → Fin d) × (Rest s → Fin n → Fin d)) where
  toFun x := (fun j a => x (s j) a.1, fun j z => x (s j) z.1, fun r => x r.1)
  invFun w := fun k => if h : ∃ j, s j = k then join A (w.1 h.choose) (w.2.1 h.choose)
    else w.2.2 ⟨k, fun j hj => h ⟨j, hj⟩⟩
  left_inv x := by
    funext k
    by_cases h : ∃ j, s j = k
    · simp only [dif_pos h]
      rw [join_restrict, h.choose_spec]
    · simp only [dif_neg h]
  right_inv w := by
    obtain ⟨y, z, u⟩ := w
    have hc : ∀ j, (⟨j, rfl⟩ : ∃ j', s j' = s j).choose = j := fun j =>
      s.injective (⟨j, rfl⟩ : ∃ j', s j' = s j).choose_spec
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · funext j a
      have h : ∃ j', s j' = s j := ⟨j, rfl⟩
      simp only [dif_pos h, hc]
      simp [join, a.2]
    · funext j a
      have h : ∃ j', s j' = s j := ⟨j, rfl⟩
      simp only [dif_pos h, hc]
      simp [join, a.2]
    · funext r
      have h : ¬ ∃ j, s j = r.1 := fun ⟨j, hj⟩ => r.2 j hj
      simp only [dif_neg h]

lemma selE_symm_sel (w : (Fin N → ↥A → Fin d) × ((Fin N → {i // i ∉ A} → Fin d) × (Rest s → Fin n → Fin d))) (j : Fin N) :
    (selE A s).symm w (s j) = join A (w.1 j) (w.2.1 j) := by
  have h : ∃ j', s j' = s j := ⟨j, rfl⟩
  have hc : h.choose = j := s.injective h.choose_spec
  show (if h : ∃ j', s j' = s j then join A (w.1 h.choose) (w.2.1 h.choose) else _) = _
  rw [dif_pos h, hc]

lemma selE_symm_rest (w : (Fin N → ↥A → Fin d) × ((Fin N → {i // i ∉ A} → Fin d) × (Rest s → Fin n → Fin d))) (r : Rest s) : (selE A s).symm w r.1 = w.2.2 r := by
  have h : ¬ ∃ j, s j = r.1 := fun ⟨j, hj⟩ => r.2 j hj
  show (if h : ∃ j, s j = r.1 then _ else w.2.2 ⟨r.1, _⟩) = _
  rw [dif_neg h]

lemma prod_split {M : Type*} [CommMonoid M] (f : Fin m → M) :
    ∏ k, f k = (∏ j, f (s j)) * ∏ r : Rest s, f r.1 := by
  rw [← Finset.prod_mul_prod_compl (Finset.univ.map s)]
  congr 1
  · rw [Finset.prod_map]
  · exact Finset.prod_subtype _ (fun k => by simp [Finset.mem_compl, Finset.mem_map]) f

/-- the tomography effect lifted to the selected copies (identity elsewhere) -/
noncomputable def Lift (F : Matrix (Fin N → ↥A → Fin d) (Fin N → ↥A → Fin d) ℂ) :
    Matrix (Fin m → Fin n → Fin d) (Fin m → Fin n → Fin d) ℂ :=
  (Matrix.kronecker F (1 : Matrix ((Fin N → {i // i ∉ A} → Fin d) × (Rest s → Fin n → Fin d))
    ((Fin N → {i // i ∉ A} → Fin d) × (Rest s → Fin n → Fin d)) ℂ)).submatrix
    (selE A s) (selE A s)

lemma Lift_one : Lift A s (1 : Matrix (Fin N → ↥A → Fin d) (Fin N → ↥A → Fin d) ℂ) = 1 := by
  ext x y
  simp only [Lift, submatrix_apply, kronecker, kroneckerMap_apply, one_apply]
  by_cases h : x = y
  · subst h; simp
  · have hne : selE A s x ≠ selE A s y := (selE A s).injective.ne h
    rw [if_neg h]
    split_ifs with h1 h2
    · exact absurd (Prod.ext h1 h2) hne
    · simp
    · simp
    · simp

lemma Lift_sum {Ω : Type} [Fintype Ω] (F : Ω → Matrix (Fin N → ↥A → Fin d) (Fin N → ↥A → Fin d) ℂ) :
    ∑ ω, Lift A s (F ω) = Lift A s (∑ ω, F ω) := by
  ext x y
  simp [Lift, Matrix.sum_apply, kronecker, kroneckerMap, Finset.sum_mul]

lemma Lift_psd {F : Matrix (Fin N → ↥A → Fin d) (Fin N → ↥A → Fin d) ℂ} (hF : F.PosSemidef) :
    (Lift A s F).PosSemidef :=
  (hF.kronecker PosSemidef.one).submatrix _

lemma trace_Lift_mul_tens (F : Matrix (Fin N → ↥A → Fin d) (Fin N → ↥A → Fin d) ℂ)
    (C : Fin m → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    (Lift A s F * tens C).trace =
      (∏ r : Rest s, (C r.1).trace) * (F * tens (fun j => ptrace A (C (s j)))).trace := by
  have key : ∀ y y' : Fin N → ↥A → Fin d,
      ∑ q : (Fin N → {i // i ∉ A} → Fin d) × (Rest s → Fin n → Fin d),
        tens C ((selE A s).symm (y', q)) ((selE A s).symm (y, q)) =
      (∏ r : Rest s, (C r.1).trace) * ∏ j, ptrace A (C (s j)) (y' j) (y j) := by
    intro y y'
    simp only [tens_apply]
    simp_rw [prod_split s (fun k => C k ((selE A s).symm _ k) ((selE A s).symm _ k))]
    simp only [selE_symm_sel, selE_symm_rest]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, mul_comm]
    congr 1
    · simp only [trace, diag]; rw [Fintype.prod_sum]
    · simp_rw [ptrace_eq]
      rw [Fintype.prod_sum]
  have h1 : (Lift A s F * tens C).trace =
      ∑ y, ∑ q, ∑ y', ∑ q', (F y y' * (1 : Matrix ((Fin N → {i // i ∉ A} → Fin d) ×
        (Rest s → Fin n → Fin d)) _ ℂ) q q') *
          tens C ((selE A s).symm (y', q')) ((selE A s).symm (y, q)) := by
    simp only [trace, diag, mul_apply, Lift, submatrix_apply]
    rw [← (selE A s).symm.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro q _
    rw [← (selE A s).symm.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro y' _
    apply Finset.sum_congr rfl; intro q' _
    simp only [Equiv.apply_symm_apply, kronecker, kroneckerMap_apply]
  rw [h1]
  have h2 : ∀ y q y', ∑ q', (F y y' * (1 : Matrix ((Fin N → {i // i ∉ A} → Fin d) ×
        (Rest s → Fin n → Fin d)) _ ℂ) q q') *
          tens C ((selE A s).symm (y', q')) ((selE A s).symm (y, q)) =
      F y y' * tens C ((selE A s).symm (y', q)) ((selE A s).symm (y, q)) := by
    intro y q y'
    simp only [one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
    rw [Finset.sum_ite_eq]; simp
  simp_rw [h2]
  simp only [trace, diag, mul_apply, tens_apply]
  simp only [tens_apply, trace, diag] at key
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y' _
  rw [← Finset.mul_sum, key]
  ring

end select

end AgnosticTNS.Aux.C27

end C27mat

section C27main
open Matrix Classical
open scoped ComplexOrder

namespace AgnosticTNS.Aux.C27

/-! ### Trace norm facts -/

section tn
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma tn_psd {X : Matrix ι ι ℂ} (hX : X.PosSemidef) : WildeQIT.traceNorm X = X.trace.re := by
  open scoped MatrixOrder in
  unfold WildeQIT.traceNorm
  rw [hX.1.eq, CFC.sqrt_mul_self X hX.nonneg]

lemma tn_add_le (X Y : Matrix ι ι ℂ) :
    WildeQIT.traceNorm (X + Y) ≤ WildeQIT.traceNorm X + WildeQIT.traceNorm Y := by
  obtain ⟨U, hU, he⟩ := (BenyOreshkov.AQEC.traceNorm_dual (X + Y)).1.1
  have hX := (BenyOreshkov.AQEC.traceNorm_dual X).1.2 ⟨U, hU, rfl⟩
  have hY := (BenyOreshkov.AQEC.traceNorm_dual Y).1.2 ⟨U, hU, rfl⟩
  rw [he, add_mul, trace_add]
  exact (norm_add_le _ _).trans (add_le_add hX hY)

lemma tn_smul_le (c : ℂ) (X : Matrix ι ι ℂ) :
    WildeQIT.traceNorm (c • X) ≤ ‖c‖ * WildeQIT.traceNorm X := by
  obtain ⟨U, hU, he⟩ := (BenyOreshkov.AQEC.traceNorm_dual (c • X)).1.1
  have hX := (BenyOreshkov.AQEC.traceNorm_dual X).1.2 ⟨U, hU, rfl⟩
  rw [he, smul_mul_assoc, trace_smul, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left hX (norm_nonneg _)

lemma trace_mul_psd_nonneg {X Y : Matrix ι ι ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace.re := by
  open scoped MatrixOrder in
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.nonneg
  rw [star_eq_conjTranspose, ← mul_assoc, trace_mul_comm, ← mul_assoc]
  exact (Complex.nonneg_iff.1 (hX.mul_mul_conjTranspose_same C).trace_nonneg).1

lemma psd_trace_ofReal {X : Matrix ι ι ℂ} (hX : X.PosSemidef) : X.trace = (X.trace.re : ℂ) := by
  have h := Complex.nonneg_iff.1 hX.trace_nonneg
  apply Complex.ext <;> simp [h.2.symm]

end tn

/-! ### The measurement -/

/-- per-copy Kraus operator: `K` on a passing copy, `S` on a failing one -/
noncomputable def Mop {X : Type} (K S : Matrix X X ℂ) (β : Bool) : Matrix X X ℂ :=
  if β then K else S

noncomputable def Gm {X : Type} [Fintype X] {m : ℕ} (K S : Matrix X X ℂ) (b : Fin m → Bool) :
    Matrix (Fin m → X) (Fin m → X) ℂ :=
  tens (fun k => Mop K S (b k))

lemma card_pass {m : ℕ} (b : Fin m → Bool) :
    Fintype.card {k // b k = true} = cnt b := by
  rw [Fintype.card_subtype]; rfl

/-- an embedding of `Fin N` into the passing copies -/
noncomputable def sel {m N : ℕ} (b : Fin m → Bool) (h : N ≤ cnt b) : Fin N ↪ Fin m :=
  (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, card_pass]; exact h :
    Fintype.card (Fin N) ≤ Fintype.card {k // b k = true})).some.trans
    (Function.Embedding.subtype _)

lemma sel_true {m N : ℕ} (b : Fin m → Bool) (h : N ≤ cnt b) (j : Fin N) : b (sel b h j) = true :=
  ((Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, card_pass]; exact h :
    Fintype.card (Fin N) ≤ Fintype.card {k // b k = true})).some j).2

noncomputable def Eop {n d m N : ℕ} (A : Finset (Fin n)) (K S : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    {Ω0 : Type} [Fintype Ω0] (F : Ω0 → Matrix (Fin N → ↥A → Fin d) (Fin N → ↥A → Fin d) ℂ)
    (ω : (Fin m → Bool) × Ω0) : Matrix (Fin m → Fin n → Fin d) (Fin m → Fin n → Fin d) ℂ :=
  if h : N ≤ cnt ω.1 then (Gm K S ω.1)ᴴ * Lift A (sel ω.1 h) (F ω.2) * Gm K S ω.1
  else ((Fintype.card Ω0 : ℂ)⁻¹) • ((Gm K S ω.1)ᴴ * Gm K S ω.1)

lemma Gm_ct_Gm {X : Type} [Fintype X] {m : ℕ} (K S : Matrix X X ℂ) (b : Fin m → Bool) :
    (Gm K S b)ᴴ * Gm K S b = tens (fun k => (Mop K S (b k))ᴴ * Mop K S (b k)) := by
  unfold Gm; rw [tens_conjTranspose, tens_mul]

lemma Gm_conj {X : Type} [Fintype X] {m : ℕ} (K S ρ : Matrix X X ℂ) (b : Fin m → Bool) :
    Gm K S b * tens (fun _ : Fin m => ρ) * (Gm K S b)ᴴ =
      tens (fun k => Mop K S (b k) * ρ * (Mop K S (b k))ᴴ) := by
  unfold Gm; rw [tens_conjTranspose, tens_mul, tens_mul]

/-- the outcome probability of a (b, ω') with enough passing copies -/
lemma trace_Eop {n d m N : ℕ} (A : Finset (Fin n)) (K S ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hS : Sᴴ * S = 1 - Kᴴ * K) (hρ : ρ.trace = 1)
    {Ω0 : Type} [Fintype Ω0] (F : Ω0 → Matrix (Fin N → ↥A → Fin d) (Fin N → ↥A → Fin d) ℂ)
    (ρA : Matrix (↥A → Fin d) (↥A → Fin d) ℂ)
    (hσ : ptrace A (K * ρ * Kᴴ) = (K * ρ * Kᴴ).trace • ρA)
    (b : Fin m → Bool) (h : N ≤ cnt b) (ω' : Ω0) :
    (Eop A K S F (b, ω') * ShadowTomography.UpperBound.tensorPow ρ m).trace =
      (∏ k, (if b k then (K * ρ * Kᴴ).trace else 1 - (K * ρ * Kᴴ).trace)) *
        (F ω' * ShadowTomography.UpperBound.tensorPow ρA N).trace := by
  set μc := (K * ρ * Kᴴ).trace
  have hE : Eop A K S F (b, ω') = (Gm K S b)ᴴ * Lift A (sel b h) (F ω') * Gm K S b := by
    unfold Eop; rw [dif_pos h]
  rw [hE, tensorPow_eq_tens, tensorPow_eq_tens]
  have : ((Gm K S b)ᴴ * Lift A (sel b h) (F ω') * Gm K S b * tens (fun _ => ρ)).trace =
      (Lift A (sel b h) (F ω') * (Gm K S b * tens (fun _ => ρ) * (Gm K S b)ᴴ)).trace := by
    rw [mul_assoc, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc]
  rw [this, Gm_conj, trace_Lift_mul_tens]
  have hsel : ∀ j, ptrace A (Mop K S (b (sel b h j)) * ρ * (Mop K S (b (sel b h j)))ᴴ) = μc • ρA := by
    intro j; rw [sel_true b h j, Mop, if_pos rfl, hσ]
  simp_rw [hsel]
  rw [tens_smul_const, mul_smul_comm, trace_smul, smul_eq_mul]
  have htr : ∀ k, (Mop K S (b k) * ρ * (Mop K S (b k))ᴴ).trace =
      if b k then μc else 1 - μc := by
    intro k
    unfold Mop
    split_ifs
    · rfl
    · rw [trace_mul_comm, ← mul_assoc, hS, sub_mul, one_mul, trace_sub, hρ,
        mul_assoc, trace_mul_comm]
  simp_rw [htr]
  rw [prod_split (sel b h) (fun k => if b k then μc else 1 - μc)]
  simp only [sel_true, if_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

end AgnosticTNS.Aux.C27
end C27main

namespace AgnosticTNS.Aux.C27

lemma part3 :
    ∀ C : ℝ, 0 < C → ∃ C' : ℝ, 0 < C' ∧ ∀ mA : ℕ → ℕ → ℝ → ℝ → ℕ,
      (∀ r D η β, 1 ≤ r → 1 ≤ D → 0 < η → 0 < β → β < 1 →
        (mA r D η β : ℝ) ≤ C * (r * D + Real.log (1 / β)) / η ^ 2) →
      ∀ (r D : ℕ) (μl μu η δ : ℝ), 1 ≤ r → 1 ≤ D → 0 < μl → μl ≤ μu → μu ≤ 1 → 0 < η → η < μu →
        0 < δ → δ < 1 →
        (⌈2 * (mA r D (η / (2 * μu)) (δ / 3) : ℝ) / μl + 8 / μl * Real.log (3 / δ) +
            2 / η ^ 2 * Real.log (6 / δ)⌉₊ : ℝ) ≤
          C' * (μu ^ 2 * (r * D + (1 + Real.log (1 / δ))) / (μl * η ^ 2) +
            (1 + Real.log (1 / δ)) / μl + (1 + Real.log (1 / δ)) / η ^ 2) := by
  intro C hC
  refine ⟨16 * C + 32, by positivity, ?_⟩
  intro mA hmA r D μl μu η δ hr hD hμl hμlu hμu hη hημ hδ hδ1
  have hμu0 : 0 < μu := lt_of_lt_of_le hμl hμlu
  have hη1 : η ≤ 1 := by linarith
  have hL0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hl3 : Real.log (3 / δ) = Real.log 3 + Real.log (1 / δ) := by
    rw [div_eq_mul_one_div 3 δ, Real.log_mul (by norm_num) (by positivity)]
  have hl6 : Real.log (6 / δ) = Real.log 6 + Real.log (1 / δ) := by
    rw [div_eq_mul_one_div 6 δ, Real.log_mul (by norm_num) (by positivity)]
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num); linarith
  have hlog6 : Real.log 6 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 6 by norm_num); linarith
  have hlog3' : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog6' : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hN := hmA r D (η / (2 * μu)) (δ / 3) hr hD (by positivity) (by positivity) (by linarith)
  have h13 : Real.log (1 / (δ / 3)) = Real.log 3 + Real.log (1 / δ) := by
    rw [show 1 / (δ / 3) = 3 / δ by field_simp]; exact hl3
  rw [h13] at hN
  generalize Real.log (1 / δ) = L at hN hL0 hl3 hl6 ⊢
  have hN0 : (0 : ℝ) ≤ (mA r D (η / (2 * μu)) (δ / 3) : ℝ) := Nat.cast_nonneg _
  generalize (mA r D (η / (2 * μu)) (δ / 3) : ℝ) = N at hN hN0 ⊢
  have hR : (0 : ℝ) ≤ (r : ℝ) * D := by positivity
  generalize (r : ℝ) * D = R at hN hR ⊢
  obtain ⟨a, ha⟩ : ∃ a, a = 1 / μl := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = 1 / η ^ 2 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have he1 : 1 ≤ e := by
    rw [he, le_div_iff₀ (by positivity), one_mul]
    nlinarith
  have hN2 : N ≤ 4 * C * μu ^ 2 * e * (R + (Real.log 3 + L)) := by
    refine hN.trans (le_of_eq ?_)
    rw [he]; field_simp; norm_num
  have hX : 2 * N / μl + 8 / μl * Real.log (3 / δ) + 2 / η ^ 2 * Real.log (6 / δ) =
      2 * N * a + 8 * a * (Real.log 3 + L) + 2 * e * (Real.log 6 + L) := by
    rw [hl3, hl6, ha, he]; ring
  have hY : μu ^ 2 * (R + (1 + L)) / (μl * η ^ 2) + (1 + L) / μl + (1 + L) / η ^ 2 =
      μu ^ 2 * (R + 1 + L) * a * e + (1 + L) * a + (1 + L) * e := by
    rw [ha, he]; field_simp; ring
  have hXnn : 0 ≤ 2 * N / μl + 8 / μl * Real.log (3 / δ) + 2 / η ^ 2 * Real.log (6 / δ) := by
    rw [hX]; positivity
  refine (Nat.ceil_lt_add_one hXnn).le.trans ?_
  rw [hX, hY]
  have hC0 : 0 ≤ C := hC.le
  have h1 : 2 * N * a ≤ 16 * C * (μu ^ 2 * (R + 1 + L) * a * e) := by
    have hm1 := mul_le_mul_of_nonneg_left hN2 (show 0 ≤ 2 * a by positivity)
    have hle : R + (Real.log 3 + L) ≤ 2 * (R + 1 + L) := by linarith
    have hm2 := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * a * (4 * C * μu ^ 2 * e) by positivity)
    have e1 : 2 * a * N = 2 * N * a := by ring
    have e2 : 2 * a * (4 * C * μu ^ 2 * e * (R + (Real.log 3 + L))) =
      2 * a * (4 * C * μu ^ 2 * e) * (R + (Real.log 3 + L)) := by ring
    have e3 : 2 * a * (4 * C * μu ^ 2 * e) * (2 * (R + 1 + L)) =
      16 * C * (μu ^ 2 * (R + 1 + L) * a * e) := by ring
    linarith
  have h2 : 8 * a * (Real.log 3 + L) ≤ 32 * ((1 + L) * a) := by
    have := mul_le_mul_of_nonneg_left (show Real.log 3 + L ≤ 4 * (1 + L) by linarith)
      (show 0 ≤ 8 * a by positivity)
    linarith
  have h3 : 2 * e * (Real.log 6 + L) + 1 ≤ 32 * ((1 + L) * e) := by
    have := mul_le_mul_of_nonneg_left (show Real.log 6 + L ≤ 5 * (1 + L) by linarith)
      (show 0 ≤ 2 * e by positivity)
    have h4 : 1 ≤ (1 + L) * e := by nlinarith
    linarith
  have hT1 : 0 ≤ μu ^ 2 * (R + 1 + L) * a * e := by positivity
  have hT2 : 0 ≤ (1 + L) * a := by positivity
  have hT3 : 0 ≤ (1 + L) * e := by positivity
  generalize μu ^ 2 * (R + 1 + L) * a * e = T1 at *
  generalize (1 + L) * a = T2 at *
  generalize (1 + L) * e = T3 at *
  have key : (16 * C + 32) * (T1 + T2 + T3) =
      16 * C * T1 + 32 * T2 + 32 * T3 + (16 * C * T2 + 16 * C * T3 + 32 * T1) := by ring
  have := mul_nonneg hC0 hT2
  have := mul_nonneg hC0 hT3
  linarith

end AgnosticTNS.Aux.C27

section C27part2
open Matrix Classical
open scoped ComplexOrder

namespace AgnosticTNS.Aux.C27

lemma cinv_card_nonneg (k : ℕ) : (0 : ℂ) ≤ (k : ℂ)⁻¹ := by
  have : (k : ℂ)⁻¹ = (((k : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [this]; exact Complex.zero_le_real.2 (by positivity)

section meas
variable {n d m N : ℕ} (A : Finset (Fin n)) (K S : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
  {Ω0 : Type} [Fintype Ω0] (F : Ω0 → Matrix (Fin N → ↥A → Fin d) (Fin N → ↥A → Fin d) ℂ)

lemma Eop_psd (hF : ∀ ω, (F ω).PosSemidef) (ω : (Fin m → Bool) × Ω0) :
    (Eop A K S F ω).PosSemidef := by
  unfold Eop
  split_ifs with h
  · exact (Lift_psd A (sel ω.1 h) (hF ω.2)).conjTranspose_mul_mul_same _
  · exact (posSemidef_conjTranspose_mul_self _).smul (cinv_card_nonneg _)

lemma sum_Eop_b (hS : Sᴴ * S = 1 - Kᴴ * K) (hFs : ∑ ω, F ω = 1) (hΩ : Nonempty Ω0)
    (b : Fin m → Bool) :
    ∑ ω', Eop A K S F (b, ω') = tens (fun k => if b k then Kᴴ * K else 1 - Kᴴ * K) := by
  have hG : (Gm K S b)ᴴ * Gm K S b = tens (fun k => if b k then Kᴴ * K else 1 - Kᴴ * K) := by
    rw [Gm_ct_Gm]; congr 1; funext k; unfold Mop; split_ifs
    · rfl
    · exact hS
  by_cases h : N ≤ cnt b
  · have : ∀ ω', Eop A K S F (b, ω') = (Gm K S b)ᴴ * Lift A (sel b h) (F ω') * Gm K S b := by
      intro ω'; unfold Eop; rw [dif_pos h]
    simp_rw [this]
    rw [← Finset.sum_mul, ← Finset.mul_sum, Lift_sum, hFs, Lift_one, mul_one, hG]
  · have : ∀ ω', Eop A K S F (b, ω') = (Fintype.card Ω0 : ℂ)⁻¹ • ((Gm K S b)ᴴ * Gm K S b) := by
      intro ω'; unfold Eop; rw [dif_neg h]
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul, hG]

lemma sum_Eop (hS : Sᴴ * S = 1 - Kᴴ * K) (hFs : ∑ ω, F ω = 1) (hΩ : Nonempty Ω0) :
    ∑ ω, Eop (m := m) A K S F ω = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_Eop_b A K S F hS hFs hΩ]
  ext x y
  rw [Matrix.sum_apply]
  simp only [tens_apply]
  rw [show (∑ b : Fin m → Bool, ∏ k, (if b k then Kᴴ * K else 1 - Kᴴ * K) (x k) (y k)) =
      ∏ k, ((Kᴴ * K) (x k) (y k) + (1 - Kᴴ * K) (x k) (y k)) from
      prod_bool_sum (fun k β => (if β then Kᴴ * K else 1 - Kᴴ * K) (x k) (y k))]
  have h1 := congrFun (congrFun (tens_one (ι := Fin m) (X := Fin n → Fin d)) x) y
  rw [tens_apply] at h1
  rw [← h1]
  congr 1; funext k
  rw [Matrix.sub_apply]; ring

end meas

/-- the estimator: rescaled tomography output when enough copies passed -/
noncomputable def estF {α Ω0 : Type} {m : ℕ} (N : ℕ) (estT : Ω0 → Matrix α α ℂ)
    (ω : (Fin m → Bool) × Ω0) : Option (Matrix α α ℂ) :=
  if N ≤ cnt ω.1 then some ((((cnt ω.1 : ℝ) / m : ℝ) : ℂ) • estT ω.2) else none

lemma estF_none {α Ω0 : Type} {m : ℕ} (N : ℕ) (estT : Ω0 → Matrix α α ℂ) (b : Fin m → Bool)
    (ω' : Ω0) (h : cnt b < N) : estF N estT (b, ω') = none := by
  unfold estF; rw [if_neg (not_le.2 h)]

lemma estF_some {α Ω0 : Type} [Fintype α] {m : ℕ} (N : ℕ) (estT : Ω0 → Matrix α α ℂ)
    (hest : ∀ ω, WildeQIT.IsDensityOperator (estT ω)) (ω : (Fin m → Bool) × Ω0)
    (M : Matrix α α ℂ) (h : estF N estT ω = some M) : M.PosSemidef ∧ M.trace.re ≤ 1 := by
  unfold estF at h
  split_ifs at h with h1
  obtain rfl := Option.some.inj h
  have hc0 : (0 : ℝ) ≤ (cnt ω.1 : ℝ) / m := by positivity
  have hc1 : (cnt ω.1 : ℝ) / m ≤ 1 := by
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    have : cnt ω.1 ≤ m := by
      unfold cnt
      exact (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  refine ⟨(hest ω.2).1.smul (Complex.zero_le_real.2 hc0), ?_⟩
  rw [trace_smul, (hest ω.2).2, smul_eq_mul, mul_one, Complex.ofReal_re]
  exact hc1

end AgnosticTNS.Aux.C27
end C27part2

section C27part2b
open Matrix Classical
open scoped ComplexOrder

namespace AgnosticTNS.Aux.C27

/-- Chernoff numerics -/
lemma chernoff_num (N m : ℕ) (μ μl η δ : ℝ) (hμl : 0 < μl) (hμ : μl ≤ μ) (hη : 0 < η)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hm : 2 * (N : ℝ) / μl + 8 / μl * Real.log (3 / δ) + 2 / η ^ 2 * Real.log (6 / δ) ≤ m) :
    2 ^ N * Real.exp (-(μ * m / 2)) ≤ δ / 3 := by
  have hL3 : 0 < Real.log (3 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hL6 : 0 ≤ Real.log (6 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have e : μl * (2 * (N : ℝ) / μl + 8 / μl * Real.log (3 / δ) + 2 / η ^ 2 * Real.log (6 / δ)) =
      2 * N + 8 * Real.log (3 / δ) + μl * (2 / η ^ 2 * Real.log (6 / δ)) := by
    field_simp
  have h1 := mul_le_mul_of_nonneg_left hm hμl.le
  have h2 : 0 ≤ μl * (2 / η ^ 2 * Real.log (6 / δ)) := by positivity
  have h3 : μl * m ≤ μ * m := mul_le_mul_of_nonneg_right hμ hm0
  have hkey : 2 * (N : ℝ) + 8 * Real.log (3 / δ) ≤ μ * m := by linarith
  have h2N : (2 : ℝ) ^ N ≤ Real.exp N := by
    rw [← mul_one (N : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  calc 2 ^ N * Real.exp (-(μ * m / 2)) ≤ Real.exp N * Real.exp (-(μ * m / 2)) :=
        mul_le_mul_of_nonneg_right h2N (Real.exp_pos _).le
    _ = Real.exp (N - μ * m / 2) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-Real.log (3 / δ)) := Real.exp_le_exp.2 (by linarith)
    _ = δ / 3 := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

/-- Hoeffding numerics -/
lemma hoeff_num (N m : ℕ) (μl η δ : ℝ) (hμl : 0 < μl) (hη : 0 < η)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hm : 2 * (N : ℝ) / μl + 8 / μl * Real.log (3 / δ) + 2 / η ^ 2 * Real.log (6 / δ) ≤ m) :
    0 < m ∧ 2 * Real.exp (-(2 * m * (η / 2) ^ 2)) ≤ δ / 3 := by
  have hL3 : 0 < Real.log (3 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hL6 : 0 ≤ Real.log (6 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have a1 : 0 ≤ 2 * (N : ℝ) / μl := by positivity
  have a2 : 0 < 8 / μl * Real.log (3 / δ) := by positivity
  have a3 : 0 ≤ 2 / η ^ 2 * Real.log (6 / δ) := by positivity
  refine ⟨by exact_mod_cast (show (0 : ℝ) < m by linarith), ?_⟩
  have hm' : 2 / η ^ 2 * Real.log (6 / δ) ≤ m := by linarith
  have hL : Real.log (6 / δ) ≤ 2 * m * (η / 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hm' (show 0 ≤ η ^ 2 / 2 by positivity)
    have e : 2 / η ^ 2 * Real.log (6 / δ) * (η ^ 2 / 2) = Real.log (6 / δ) := by field_simp
    nlinarith
  calc 2 * Real.exp (-(2 * m * (η / 2) ^ 2)) ≤ 2 * Real.exp (-Real.log (6 / δ)) := by
        gcongr
    _ = δ / 3 := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp; norm_num

lemma part1 {n d : ℕ} (K : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (A : Finset (Fin n))
    (μu η : ℝ) (h : μu ≤ η) (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) (h2 : (K * ρ * Kᴴ).trace.re ≤ μu) :
    WildeQIT.traceNorm (ptrace A (K * ρ * Kᴴ) - 0) ≤ η := by
  rw [sub_zero, tn_psd (ptrace_psd A (hρ.1.mul_mul_conjTranspose_same K)), trace_ptrace]
  linarith

end AgnosticTNS.Aux.C27
end C27part2b

section C27part2c
open Matrix Classical
open scoped ComplexOrder

namespace AgnosticTNS.Aux.C27

lemma tn_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    0 ≤ WildeQIT.traceNorm X := by
  obtain ⟨U, hU, he⟩ := (BenyOreshkov.AQEC.traceNorm_dual X).1.1
  rw [he]; exact norm_nonneg _

lemma success {n d m N : ℕ} (A : Finset (Fin n)) (K S : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hS : Sᴴ * S = 1 - Kᴴ * K)
    {Ω0 : Type} [Fintype Ω0] (F : Ω0 → Matrix (Fin N → ↥A → Fin d) (Fin N → ↥A → Fin d) ℂ)
    (hFpsd : ∀ ω, (F ω).PosSemidef)
    (estT : Ω0 → Matrix (↥A → Fin d) (↥A → Fin d) ℂ)
    (hest : ∀ ω, WildeQIT.IsDensityOperator (estT ω)) (r : ℕ) (μl μu η δ : ℝ)
    (hμl : 0 < μl) (hμu : μu ≤ 1) (hη : 0 < η) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hguar : ∀ ρ : Matrix (↥A → Fin d) (↥A → Fin d) ℂ, WildeQIT.IsDensityOperator ρ → ρ.rank ≤ r →
      1 - δ / 3 ≤ ∑ ω, if WildeQIT.traceNorm (ρ - estT ω) ≤ η / (2 * μu) then
        (F ω * ShadowTomography.UpperBound.tensorPow ρ N).trace.re else 0)
    (hm : 2 * (N : ℝ) / μl + 8 / μl * Real.log (3 / δ) + 2 / η ^ 2 * Real.log (6 / δ) ≤ m)
    (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (h1 : μl ≤ (K * ρ * Kᴴ).trace.re) (h2 : (K * ρ * Kᴴ).trace.re ≤ μu)
    (hrk : (ptrace A (K * ρ * Kᴴ)).rank ≤ r) :
    1 - δ ≤ ∑ ω, if ∃ M, estF N estT ω = some M ∧
        WildeQIT.traceNorm (ptrace A (K * ρ * Kᴴ) - M) ≤ η then
      (Eop A K S F ω * ShadowTomography.UpperBound.tensorPow ρ m).trace.re else 0 := by
  have hKρ : (K * ρ * Kᴴ).PosSemidef := hρ.1.mul_mul_conjTranspose_same K
  have hμcR : (K * ρ * Kᴴ).trace = (((K * ρ * Kᴴ).trace.re : ℝ) : ℂ) := psd_trace_ofReal hKρ
  set μ := (K * ρ * Kᴴ).trace.re with hμdef
  have hμ0 : 0 < μ := lt_of_lt_of_le hμl h1
  have hμ1 : μ ≤ 1 := h2.trans hμu
  have hμu0 : 0 < μu := hμ0.trans_le h2
  have hσpsd : (ptrace A (K * ρ * Kᴴ)).PosSemidef := ptrace_psd A hKρ
  have hσtr : (ptrace A (K * ρ * Kᴴ)).trace = (μ : ℂ) := by rw [trace_ptrace]; exact hμcR
  set σ := ptrace A (K * ρ * Kᴴ) with hσdef
  set ρA := ((μ⁻¹ : ℝ) : ℂ) • σ with hρAdef
  have hσ : σ = (K * ρ * Kᴴ).trace • ρA := by
    rw [hρAdef, smul_smul, hμcR, ← Complex.ofReal_mul, mul_inv_cancel₀ hμ0.ne',
      Complex.ofReal_one, one_smul]
  have hσ' : σ = (μ : ℂ) • ρA := by rw [hσ, hμcR]
  have hρA : WildeQIT.IsDensityOperator ρA := by
    refine ⟨hσpsd.smul (Complex.zero_le_real.2 (inv_nonneg.2 hμ0.le)), ?_⟩
    rw [hρAdef, trace_smul, hσtr, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hμ0.ne',
      Complex.ofReal_one]
  have hrkA : ρA.rank ≤ r := by
    have : ρA = (((μ⁻¹ : ℝ) : ℂ) • (1 : Matrix (↥A → Fin d) (↥A → Fin d) ℂ)) * σ := by
      rw [smul_mul_assoc, one_mul]
    rw [this]; exact (rank_mul_le_right _ _).trans hrk
  have hG := hguar ρA hρA hrkA
  -- per-outcome lower bound
  set gb : (Fin m → Bool) → Prop := fun b => N ≤ cnt b ∧ |(cnt b : ℝ) / m - μ| ≤ η / 2 with hgb
  set X : Ω0 → ℝ := fun ω' => if WildeQIT.traceNorm (ρA - estT ω') ≤ η / (2 * μu) then
      (F ω' * ShadowTomography.UpperBound.tensorPow ρA N).trace.re else 0 with hX
  have hterm : ∀ b ω', (if gb b then wt μ b * X ω' else 0) ≤
      (if ∃ M, estF N estT (b, ω') = some M ∧ WildeQIT.traceNorm (σ - M) ≤ η then
        (Eop A K S F (b, ω') * ShadowTomography.UpperBound.tensorPow ρ m).trace.re else 0) := by
    intro b ω'
    have hnn : 0 ≤ (Eop A K S F (b, ω') * ShadowTomography.UpperBound.tensorPow ρ m).trace.re := by
      rw [tensorPow_eq_tens]
      exact trace_mul_psd_nonneg (Eop_psd A K S F hFpsd _) (tens_psd hρ.1)
    have hnn' : 0 ≤ (if ∃ M, estF N estT (b, ω') = some M ∧ WildeQIT.traceNorm (σ - M) ≤ η then
        (Eop A K S F (b, ω') * ShadowTomography.UpperBound.tensorPow ρ m).trace.re else 0) := by
      split_ifs <;> first | exact hnn | exact le_refl _
    by_cases hb : gb b
    swap
    · rw [if_neg hb]; exact hnn'
    rw [if_pos hb]
    by_cases ht : WildeQIT.traceNorm (ρA - estT ω') ≤ η / (2 * μu)
    swap
    · simp only [hX, if_neg ht, mul_zero]; exact hnn'
    simp only [hX, if_pos ht]
    obtain ⟨hb1, hb2⟩ := hb
    set c : ℝ := (cnt b : ℝ) / m with hc
    have hest1 : estF N estT (b, ω') = some ((c : ℂ) • estT ω') := by
      unfold estF; rw [if_pos hb1]
    have hbound : WildeQIT.traceNorm (σ - (c : ℂ) • estT ω') ≤ η := by
      have e : σ - (c : ℂ) • estT ω' = (μ : ℂ) • (ρA - estT ω') + ((μ - c : ℝ) : ℂ) • estT ω' := by
        rw [hσ']; push_cast; simp only [smul_sub, sub_smul]; abel
      rw [e]
      have t1 := tn_smul_le (μ : ℂ) (ρA - estT ω')
      have t2 := tn_smul_le ((μ - c : ℝ) : ℂ) (estT ω')
      have t3 := tn_add_le ((μ : ℂ) • (ρA - estT ω')) (((μ - c : ℝ) : ℂ) • estT ω')
      rw [Complex.norm_of_nonneg hμ0.le] at t1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at t2
      have hE1 : WildeQIT.traceNorm (estT ω') = 1 := by
        rw [tn_psd (hest ω').1, (hest ω').2, Complex.one_re]
      rw [hE1, mul_one] at t2
      have t4 : μ * WildeQIT.traceNorm (ρA - estT ω') ≤ η / 2 := by
        calc μ * WildeQIT.traceNorm (ρA - estT ω') ≤ μu * (η / (2 * μu)) :=
              mul_le_mul h2 ht (tn_nonneg _) hμu0.le
          _ = η / 2 := by field_simp
      linarith
    rw [if_pos ⟨_, hest1, hbound⟩, trace_Eop A K S ρ hS hρ.2 F ρA hσ b hb1 ω']
    have hw : (∏ k, (if b k then (K * ρ * Kᴴ).trace else 1 - (K * ρ * Kᴴ).trace)) =
        ((wt μ b : ℝ) : ℂ) := by
      rw [hμcR]; simp only [wt, Complex.ofReal_prod]
      congr 1; funext k; split_ifs <;> push_cast <;> rfl
    rw [hw, Complex.re_ofReal_mul]
  -- sum up
  rw [Fintype.sum_prod_type]
  have hstep1 : ∑ b, (if gb b then wt μ b * (1 - δ / 3) else 0) ≤
      ∑ b, ∑ ω', (if gb b then wt μ b * X ω' else 0) := by
    apply Finset.sum_le_sum; intro b _
    by_cases hb : gb b
    · simp only [if_pos hb]; rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hG (wt_nonneg hμ0.le hμ1 b)
    · simp [if_neg hb]
  have hstep2 : ∑ b, ∑ ω', (if gb b then wt μ b * X ω' else 0) ≤
      ∑ b, ∑ ω', (if ∃ M, estF N estT (b, ω') = some M ∧ WildeQIT.traceNorm (σ - M) ≤ η then
        (Eop A K S F (b, ω') * ShadowTomography.UpperBound.tensorPow ρ m).trace.re else 0) :=
    Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun ω' _ => hterm b ω'
  -- probability of good b
  obtain ⟨hm0, hH⟩ := hoeff_num N m μl η δ hμl hη hδ hδ1 hm
  have hC := chernoff_num N m μ μl η δ hμl h1 hη hδ hδ1 hm
  have hT1 := tail_lt_le (m := m) hμ0.le hμ1 N
  have hT2 := tail_dev hm0 hμ0.le hμ1 (s := η / 2) (by positivity)
  have hpt : ∀ b : Fin m → Bool, wt μ b ≤ (if gb b then wt μ b else 0) +
      (if cnt b < N then wt μ b else 0) +
      (if η / 2 < |(cnt b : ℝ) / m - μ| then wt μ b else 0) := by
    intro b
    have hw := wt_nonneg hμ0.le hμ1 b
    by_cases ha : N ≤ cnt b
    · by_cases hb : |(cnt b : ℝ) / m - μ| ≤ η / 2
      · rw [if_pos ⟨ha, hb⟩, if_neg (not_lt.2 ha), if_neg (not_lt.2 hb)]; linarith
      · rw [if_neg (fun h => hb h.2), if_neg (not_lt.2 ha), if_pos (not_le.1 hb)]; linarith
    · rw [if_neg (fun h => ha h.1), if_pos (not_le.1 ha)]
      split_ifs <;> linarith
  have hsumw := sum_wt (m := m) μ
  have hgood : 1 - 2 * δ / 3 ≤ ∑ b, (if gb b then wt μ b else 0) := by
    have := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => hpt b)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsumw] at this
    linarith
  have hfac : ∑ b, (if gb b then wt μ b * (1 - δ / 3) else 0) =
      (∑ b, (if gb b then wt μ b else 0)) * (1 - δ / 3) := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b _; split_ifs <;> simp
  have hfin : 1 - δ ≤ (∑ b, (if gb b then wt μ b else 0)) * (1 - δ / 3) := by
    have := mul_le_mul_of_nonneg_right hgood (show 0 ≤ 1 - δ / 3 by linarith)
    nlinarith
  linarith

end AgnosticTNS.Aux.C27
end C27part2c

section C27part2d
open Matrix Classical
open scoped ComplexOrder

namespace AgnosticTNS.Aux.C27

lemma nt_card {mA : ℕ → ℕ → ℝ → ℝ → ℕ} (hT : NormTomography mA) (α : Type) [Fintype α]
    [DecidableEq α] (D r : ℕ) (η β : ℝ) (hD : Fintype.card α = D) (hr : 1 ≤ r) (hη : 0 < η)
    (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ (Ω : Type) (_ : Fintype Ω) (E : Ω → Matrix (Fin (mA r D η β) → α) (Fin (mA r D η β) → α) ℂ)
      (est : Ω → Matrix α α ℂ),
      (∀ ω, (E ω).PosSemidef) ∧ ∑ ω, E ω = 1 ∧ (∀ ω, WildeQIT.IsDensityOperator (est ω)) ∧
      ∀ ρ : Matrix α α ℂ, WildeQIT.IsDensityOperator ρ → ρ.rank ≤ r →
        1 - β ≤ ∑ ω, if WildeQIT.traceNorm (ρ - est ω) ≤ η then
          (E ω * ShadowTomography.UpperBound.tensorPow ρ (mA r D η β)).trace.re else 0 := by
  subst hD; exact hT α r η β hr hη hβ hβ1

lemma part2 {n d : ℕ} (mA : ℕ → ℕ → ℝ → ℝ → ℕ) (hT : NormTomography mA)
    (K : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hK : (1 - Kᴴ * K).PosSemidef)
    (A : Finset (Fin n)) (r : ℕ) (μl μu η δ : ℝ) (hd : 2 ≤ d) (hr : 1 ≤ r) (hμl : 0 < μl)
    (hμ : μl ≤ μu) (hμu : μu ≤ 1) (hη : 0 < η) (hδ : 0 < δ) (hδ1 : δ < 1) (hημ : η < μu) (m : ℕ)
    (hm : 2 * (mA r (d ^ A.card) (η / (2 * μu)) (δ / 3) : ℝ) / μl + 8 / μl * Real.log (3 / δ) +
      2 / η ^ 2 * Real.log (6 / δ) ≤ m) :
    ∃ (Ω : Type) (_ : Fintype Ω)
      (E : (Fin m → Bool) × Ω → Matrix (Fin m → Fin n → Fin d) (Fin m → Fin n → Fin d) ℂ)
      (est : (Fin m → Bool) × Ω → Option (Matrix (↥A → Fin d) (↥A → Fin d) ℂ)),
      (∀ ω, (E ω).PosSemidef) ∧ ∑ ω, E ω = 1 ∧
      (∀ b, ∑ ω', E (b, ω') =
        Matrix.of fun x y => ∏ k, (if b k then Kᴴ * K else 1 - Kᴴ * K) (x k) (y k)) ∧
      (∀ b ω', (Finset.univ.filter fun k => b k = true).card <
        mA r (d ^ A.card) (η / (2 * μu)) (δ / 3) → est (b, ω') = none) ∧
      (∀ ω M, est ω = some M → M.PosSemidef ∧ M.trace.re ≤ 1) ∧
      ∀ ρ, WildeQIT.IsDensityOperator ρ → μl ≤ (K * ρ * Kᴴ).trace.re →
        (K * ρ * Kᴴ).trace.re ≤ μu → (ptrace A (K * ρ * Kᴴ)).rank ≤ r →
        1 - δ ≤ ∑ ω, if ∃ M, est ω = some M ∧ WildeQIT.traceNorm (ptrace A (K * ρ * Kᴴ) - M) ≤ η
          then (E ω * ShadowTomography.UpperBound.tensorPow ρ m).trace.re else 0 := by
  have hμu0 : 0 < μu := by linarith
  obtain ⟨Ω0, hΩ0, F, estT, hFpsd, hFs, hest, hguar⟩ := nt_card hT (↥A → Fin d) (d ^ A.card) r
    (η / (2 * μu)) (δ / 3) (by simp) hr (by positivity) (by positivity) (by linarith)
  obtain ⟨S0, hS0⟩ : ∃ S0 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ, S0ᴴ * S0 = 1 - Kᴴ * K := by
    open scoped MatrixOrder in
    obtain ⟨S0, hS0⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hK.nonneg
    exact ⟨S0, hS0.symm⟩
  have hΩne : Nonempty Ω0 := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 := congrFun (congrFun hFs (fun _ _ => ⟨0, by omega⟩)) (fun _ _ => ⟨0, by omega⟩)
    simp [Finset.univ_eq_empty] at h0
  refine ⟨Ω0, hΩ0, Eop A K S0 F,
    estF (mA r (d ^ A.card) (η / (2 * μu)) (δ / 3)) estT, Eop_psd A K S0 F hFpsd,
    sum_Eop A K S0 F hS0 hFs hΩne, fun b => sum_Eop_b A K S0 F hS0 hFs hΩne b,
    fun b ω' h => estF_none _ estT b ω' h, estF_some _ estT hest,
    fun ρ hρ h1 h2 hrk => success A K S0 hS0 F hFpsd estT hest r μl μu η δ hμl hμu hη hδ hδ1
      hguar hm ρ hρ h1 h2 hrk⟩

theorem main_result :

    (∀ {n d : ℕ}, 1 ≤ n → 2 ≤ d → ∀ mA : ℕ → ℕ → ℝ → ℝ → ℕ, NormTomography mA →
      ∀ (K : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ), (1 - Kᴴ * K).PosSemidef →
      ∀ (A : Finset (Fin n)) (r : ℕ) (μl μu η δ : ℝ), 1 ≤ r → 0 < μl → μl ≤ μu → μu ≤ 1 → 0 < η →
        0 < δ → δ < 1 →
        (μu ≤ η → ∀ ρ, WildeQIT.IsDensityOperator ρ → μl ≤ (K * ρ * Kᴴ).trace.re →
          (K * ρ * Kᴴ).trace.re ≤ μu → WildeQIT.traceNorm (ptrace A (K * ρ * Kᴴ) - 0) ≤ η) ∧
        (η < μu →
          ∃ (Ω : Type) (_ : Fintype Ω)
            (E : (Fin ⌈2 * (mA r (d ^ A.card) (η / (2 * μu)) (δ / 3) : ℝ) / μl +
                    8 / μl * Real.log (3 / δ) + 2 / η ^ 2 * Real.log (6 / δ)⌉₊ → Bool) × Ω →
              Matrix (Fin ⌈2 * (mA r (d ^ A.card) (η / (2 * μu)) (δ / 3) : ℝ) / μl +
                    8 / μl * Real.log (3 / δ) + 2 / η ^ 2 * Real.log (6 / δ)⌉₊ → Fin n → Fin d)
                (Fin ⌈2 * (mA r (d ^ A.card) (η / (2 * μu)) (δ / 3) : ℝ) / μl +
                    8 / μl * Real.log (3 / δ) + 2 / η ^ 2 * Real.log (6 / δ)⌉₊ → Fin n → Fin d) ℂ)
            (est : (Fin ⌈2 * (mA r (d ^ A.card) (η / (2 * μu)) (δ / 3) : ℝ) / μl +
                    8 / μl * Real.log (3 / δ) + 2 / η ^ 2 * Real.log (6 / δ)⌉₊ → Bool) × Ω →
              Option (Matrix (↥A → Fin d) (↥A → Fin d) ℂ)),
            (∀ ω, (E ω).PosSemidef) ∧ ∑ ω, E ω = 1 ∧
            (∀ b, ∑ ω', E (b, ω') =
              Matrix.of fun x y => ∏ k, (if b k then Kᴴ * K else 1 - Kᴴ * K) (x k) (y k)) ∧
            (∀ b ω', (Finset.univ.filter fun k => b k = true).card <
              mA r (d ^ A.card) (η / (2 * μu)) (δ / 3) → est (b, ω') = none) ∧
            (∀ ω M, est ω = some M → M.PosSemidef ∧ M.trace.re ≤ 1) ∧
            ∀ ρ, WildeQIT.IsDensityOperator ρ → μl ≤ (K * ρ * Kᴴ).trace.re →
              (K * ρ * Kᴴ).trace.re ≤ μu → (ptrace A (K * ρ * Kᴴ)).rank ≤ r →
              1 - δ ≤ ∑ ω, if ∃ M, est ω = some M ∧ WildeQIT.traceNorm (ptrace A (K * ρ * Kᴴ) - M) ≤ η
                then (E ω * ShadowTomography.UpperBound.tensorPow ρ _).trace.re else 0)) ∧
    ∀ C : ℝ, 0 < C → ∃ C' : ℝ, 0 < C' ∧ ∀ mA : ℕ → ℕ → ℝ → ℝ → ℕ,
      (∀ r D η β, 1 ≤ r → 1 ≤ D → 0 < η → 0 < β → β < 1 →
        (mA r D η β : ℝ) ≤ C * (r * D + Real.log (1 / β)) / η ^ 2) →
      ∀ (r D : ℕ) (μl μu η δ : ℝ), 1 ≤ r → 1 ≤ D → 0 < μl → μl ≤ μu → μu ≤ 1 → 0 < η → η < μu →
        0 < δ → δ < 1 →
        (⌈2 * (mA r D (η / (2 * μu)) (δ / 3) : ℝ) / μl + 8 / μl * Real.log (3 / δ) +
            2 / η ^ 2 * Real.log (6 / δ)⌉₊ : ℝ) ≤
          C' * (μu ^ 2 * (r * D + (1 + Real.log (1 / δ))) / (μl * η ^ 2) +
            (1 + Real.log (1 / δ)) / μl + (1 + Real.log (1 / δ)) / η ^ 2) := by
  refine ⟨?_, part3⟩
  intro n d hn hd mA hT K hK A r μl μu η δ hr hμl hμ hμu hη hδ hδ1
  refine ⟨fun h ρ hρ _ h2 => part1 K A μu η h ρ hρ h2, fun hημ => ?_⟩
  exact part2 mA hT K hK A r μl μu η δ hd hr hμl hμ hμu hη hδ hδ1 hημ _ (Nat.le_ceil _)

end AgnosticTNS.Aux.C27
end C27part2d

open Matrix
open scoped ComplexOrder
open Classical
open AgnosticTNS

theorem solution :
    (∀ {n d : ℕ}, 1 ≤ n → 2 ≤ d → ∀ mA : ℕ → ℕ → ℝ → ℝ → ℕ, NormTomography mA →
      ∀ (K : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ), (1 - Kᴴ * K).PosSemidef →
      ∀ (A : Finset (Fin n)) (r : ℕ) (μl μu η δ : ℝ), 1 ≤ r → 0 < μl → μl ≤ μu → μu ≤ 1 → 0 < η →
        0 < δ → δ < 1 →
        (μu ≤ η → ∀ ρ, WildeQIT.IsDensityOperator ρ → μl ≤ (K * ρ * Kᴴ).trace.re →
          (K * ρ * Kᴴ).trace.re ≤ μu → WildeQIT.traceNorm (ptrace A (K * ρ * Kᴴ) - 0) ≤ η) ∧
        (η < μu →
          ∃ (Ω : Type) (_ : Fintype Ω)
            (E : (Fin ⌈2 * (mA r (d ^ A.card) (η / (2 * μu)) (δ / 3) : ℝ) / μl +
                    8 / μl * Real.log (3 / δ) + 2 / η ^ 2 * Real.log (6 / δ)⌉₊ → Bool) × Ω →
              Matrix (Fin ⌈2 * (mA r (d ^ A.card) (η / (2 * μu)) (δ / 3) : ℝ) / μl +
                    8 / μl * Real.log (3 / δ) + 2 / η ^ 2 * Real.log (6 / δ)⌉₊ → Fin n → Fin d)
                (Fin ⌈2 * (mA r (d ^ A.card) (η / (2 * μu)) (δ / 3) : ℝ) / μl +
                    8 / μl * Real.log (3 / δ) + 2 / η ^ 2 * Real.log (6 / δ)⌉₊ → Fin n → Fin d) ℂ)
            (est : (Fin ⌈2 * (mA r (d ^ A.card) (η / (2 * μu)) (δ / 3) : ℝ) / μl +
                    8 / μl * Real.log (3 / δ) + 2 / η ^ 2 * Real.log (6 / δ)⌉₊ → Bool) × Ω →
              Option (Matrix (↥A → Fin d) (↥A → Fin d) ℂ)),
            (∀ ω, (E ω).PosSemidef) ∧ ∑ ω, E ω = 1 ∧
            (∀ b, ∑ ω', E (b, ω') =
              Matrix.of fun x y => ∏ k, (if b k then Kᴴ * K else 1 - Kᴴ * K) (x k) (y k)) ∧
            (∀ b ω', (Finset.univ.filter fun k => b k = true).card <
              mA r (d ^ A.card) (η / (2 * μu)) (δ / 3) → est (b, ω') = none) ∧
            (∀ ω M, est ω = some M → M.PosSemidef ∧ M.trace.re ≤ 1) ∧
            ∀ ρ, WildeQIT.IsDensityOperator ρ → μl ≤ (K * ρ * Kᴴ).trace.re →
              (K * ρ * Kᴴ).trace.re ≤ μu → (ptrace A (K * ρ * Kᴴ)).rank ≤ r →
              1 - δ ≤ ∑ ω, if ∃ M, est ω = some M ∧ WildeQIT.traceNorm (ptrace A (K * ρ * Kᴴ) - M) ≤ η
                then (E ω * ShadowTomography.UpperBound.tensorPow ρ _).trace.re else 0)) ∧
    ∀ C : ℝ, 0 < C → ∃ C' : ℝ, 0 < C' ∧ ∀ mA : ℕ → ℕ → ℝ → ℝ → ℕ,
      (∀ r D η β, 1 ≤ r → 1 ≤ D → 0 < η → 0 < β → β < 1 →
        (mA r D η β : ℝ) ≤ C * (r * D + Real.log (1 / β)) / η ^ 2) →
      ∀ (r D : ℕ) (μl μu η δ : ℝ), 1 ≤ r → 1 ≤ D → 0 < μl → μl ≤ μu → μu ≤ 1 → 0 < η → η < μu →
        0 < δ → δ < 1 →
        (⌈2 * (mA r D (η / (2 * μu)) (δ / 3) : ℝ) / μl + 8 / μl * Real.log (3 / δ) +
            2 / η ^ 2 * Real.log (6 / δ)⌉₊ : ℝ) ≤
          C' * (μu ^ 2 * (r * D + (1 + Real.log (1 / δ))) / (μl * η ^ 2) +
            (1 + Real.log (1 / δ)) / μl + (1 + Real.log (1 / δ)) / η ^ 2) :=
  AgnosticTNS.Aux.C27.main_result
