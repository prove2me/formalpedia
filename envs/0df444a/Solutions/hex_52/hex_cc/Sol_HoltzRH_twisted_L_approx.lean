-- Prove2me | solution 1 for HoltzRH.twisted_L_approx
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-04T19:04:12.599521+00:00
-- url     : https://prove2.me/submissions/90e9ebe7-76b4-4e6e-b1a9-633a4b712d76

import Mathlib
import Definitions.hex_bb.hex_cc.Def_HoltzRH
import Theorems.hex_b2.hex_99.Thm_CharacterSums_polya_vinogradov

/-!
Approximate formula for twisted Dirichlet L-functions (cf. Montgomery–Vaughan, Thm 9.18).

* Character sums: the Legendre character mod `d` is primitive, so Pólya–Vinogradov bounds its
  sums over intervals by `2√d(1+log d)`; splitting `n < m` into residue classes mod `Q` bounds the
  partial sums of `quadTwist ψ d` by `Q·2√d(1+log d) + Q`.
* Analytic part: for a nonprincipal `χ` with partial sums bounded by `B`, the tail
  `L(s,χ) - ∑_{n ≤ V} χ(n) n^{-s}` equals `s · ∫_V^∞ S(t) t^{-s-1} dt` (Abel summation, via
  `LSeries_eq_mul_integral'` for `Re s > 1` and the identity theorem on `Re s > 0`, the integral
  being a Mellin transform, holomorphic there), hence has norm `≤ 2B‖s‖V^{-σ}/σ`.
-/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

section AnalyticPart
open Finset MeasureTheory Filter Topology

namespace HoltzRH.LApprox

/-- Partial sums of the tail coefficients. -/
lemma tail_partial_sum {N : ℕ} (χ : DirichletCharacter ℂ N) (V m : ℕ) :
    ∑ k ∈ range m, (if V < k then χ k else 0) =
      ∑ k ∈ range m, χ k - ∑ k ∈ range (min m (V + 1)), χ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    by_cases h : V < m
    · rw [if_pos h, min_eq_right (by omega), min_eq_right (by omega)]; ring
    · rw [if_neg h, min_eq_left (by omega), min_eq_left (by omega), sum_range_succ]; ring

lemma sum_Icc_eq_sum_range (f : ℕ → ℂ) (hf : f 0 = 0) (m : ℕ) :
    ∑ k ∈ Icc 1 m, f k = ∑ k ∈ range (m + 1), f k := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), hf, zero_add]
  rfl

theorem tail_bound {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (B : ℝ)
    (hB : ∀ m : ℕ, ‖∑ n ∈ range m, χ n‖ ≤ B) {s : ℂ} (hs : 0 < s.re) {V : ℕ} (hV : 1 ≤ V) :
    ‖DirichletCharacter.LFunction χ s - ∑ n ∈ Icc 1 V, χ n * (n : ℂ) ^ (-s)‖
      ≤ ‖s‖ * (2 * B) * (V : ℝ) ^ (-s.re) / s.re := by
  set f : ℕ → ℂ := fun n ↦ if V < n then χ n else 0 with hf_def
  set T : ℝ → ℂ := fun t ↦ ∑ k ∈ Icc 1 ⌊t⌋₊, f k with hT_def
  have hf0 : f 0 = 0 := by simp [hf_def]
  have hT_bound : ∀ t, ‖T t‖ ≤ 2 * B := by
    intro t
    simp only [hT_def]
    rw [sum_Icc_eq_sum_range f hf0, hf_def, tail_partial_sum]
    refine (norm_sub_le _ _).trans ?_
    linarith [hB (⌊t⌋₊ + 1), hB (min (⌊t⌋₊ + 1) (V + 1))]
  have hT_zero : ∀ t : ℝ, t < V + 1 → T t = 0 := by
    intro t ht
    have : ⌊t⌋₊ < V + 1 := (Nat.floor_lt' (by omega)).2 (by exact_mod_cast ht)
    simp only [hT_def]
    refine sum_eq_zero fun k hk ↦ ?_
    simp only [mem_Icc] at hk
    simp only [hf_def, if_neg (show ¬ V < k by omega)]
  have hT_meas : Measurable T :=
    (measurable_from_nat (f := fun n : ℕ ↦ ∑ k ∈ Icc 1 n, f k)).comp Nat.measurable_floor
  -- the auxiliary function G
  set G : ℂ → ℂ := fun z ↦ z * mellin T (-z) with hG_def
  set F : ℂ → ℂ := fun z ↦ DirichletCharacter.LFunction χ z - ∑ n ∈ Icc 1 V, χ n * (n : ℂ) ^ (-z)
    with hF_def
  set U : Set ℂ := {z | 0 < z.re} with hU_def
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  -- G is differentiable on U
  have hG_diff : DifferentiableOn ℂ G U := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    have hloc : LocallyIntegrableOn T (Set.Ioi 0) := by
      intro x _
      refine ⟨Set.Ioo (x - 1) (x + 1), mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith)
        (by linarith)), ?_⟩
      exact Measure.integrableOn_of_bounded (M := 2 * B) measure_Ioo_lt_top.ne
        hT_meas.aestronglyMeasurable (Eventually.of_forall hT_bound)
    have hm : DifferentiableAt ℂ (mellin T) (-z) := by
      refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -z.re - 1) hloc ?_ ?_ ?_ ?_
      · refine Asymptotics.IsBigO.of_bound (2 * B) (Eventually.of_forall fun t ↦ ?_)
        simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
        exact hT_bound t
      · simp only [Complex.neg_re]; simp only [U, Set.mem_ofPred_eq] at hz; linarith
      · refine EventuallyEq.trans_isBigO (f₂ := fun _ ↦ (0 : ℂ)) ?_ (Asymptotics.isBigO_zero _ _)
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
        exact hT_zero t (by have := ht.2; have : (1 : ℝ) ≤ V := by exact_mod_cast hV
                            linarith)
      · simp only [Complex.neg_re]; linarith
    exact differentiableAt_id.mul (hm.comp z differentiableAt_id.neg)
  have hF_diff : DifferentiableOn ℂ F U := by
    intro z _
    refine DifferentiableAt.differentiableWithinAt ?_
    refine ((DirichletCharacter.differentiable_LFunction hχ) z).sub ?_
    refine DifferentiableAt.fun_sum fun n hn ↦ ?_
    have hn0 : (n : ℂ) ≠ 0 := by
      simp only [mem_Icc] at hn; exact_mod_cast (show n ≠ 0 by omega)
    exact ((differentiableAt_id.neg).const_cpow (Or.inl hn0)).const_mul _
  -- equality for Re z > 1
  have hEq1 : ∀ z : ℂ, 1 < z.re → F z = G z := by
    intro z hz
    have hO : (fun n ↦ ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
      rw [Real.rpow_one, one_mul, Real.norm_natCast, Real.norm_of_nonneg
        (sum_nonneg fun _ _ ↦ norm_nonneg _)]
      calc ∑ k ∈ Icc 1 n, ‖f k‖ ≤ ∑ k ∈ Icc 1 n, (1 : ℝ) := by
            refine sum_le_sum fun k _ ↦ ?_
            simp only [hf_def]; split_ifs
            · exact DirichletCharacter.norm_le_one χ _
            · simp
        _ = n := by simp
    have hfs : LSeriesSummable f z := LSeriesSummable_of_sum_norm_bigO hO zero_le_one hz
    have hrep := LSeries_eq_mul_integral' f zero_le_one hz hO
    -- LSeries f = LFunction - finite sum
    set g : ℕ → ℂ := fun n ↦ if V < n then 0 else χ n with hg_def
    have hfg : f = (fun n : ℕ ↦ χ (n : ZMod N)) - g := by
      funext n; simp only [hf_def, hg_def, Pi.sub_apply]; split_ifs <;> simp
    have hgs : LSeriesSummable g z := by
      refine summable_of_ne_finset_zero (s := range (V + 1)) fun n hn ↦ ?_
      simp only [mem_range, not_lt] at hn
      simp [LSeries.term_def, hg_def, if_pos (show V < n by omega)]
    have hLg : LSeries g z = ∑ n ∈ Icc 1 V, χ n * (n : ℂ) ^ (-z) := by
      rw [LSeries, tsum_eq_sum (s := range (V + 1))]
      · rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
        simp only [LSeries.term_zero, zero_add]
        refine sum_congr rfl fun n hn ↦ ?_
        simp only [mem_Icc] at hn
        rw [LSeries.term_of_ne_zero (by omega)]
        simp only [hg_def, if_neg (show ¬ V < n by omega)]
        rw [Complex.cpow_neg, div_eq_mul_inv]
      · intro n hn
        simp only [mem_range, not_lt] at hn
        simp [LSeries.term_def, hg_def, if_pos (show V < n by omega)]
    have hLf : LSeries f z = F z := by
      rw [hfg, LSeries_sub (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz) hgs, hLg,
        ← DirichletCharacter.LFunction_eq_LSeries χ hz]
    rw [← hLf, hrep]
    simp only [hG_def, mellin]
    congr 1
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Set.Ioi_subset_Ioi zero_le_one)]
    · refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp only [smul_eq_mul]
      rw [mul_comm]; congr 2; ring
    · intro t ht
      simp only [Set.mem_sdiff, Set.mem_Ioi, not_lt] at ht
      have : (1 : ℝ) ≤ V := by exact_mod_cast hV
      exact mul_eq_zero_of_left (hT_zero t (by linarith)) _
  -- identity theorem
  have hEq : Set.EqOn F G U := by
    refine (hF_diff.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
      (hG_diff.analyticOnNhd hUo) ((convex_halfSpace_re_gt 0).isPreconnected)
      (z₀ := 2) (by simp [U]) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    exact hEq1 z hz
  -- bound on G
  change ‖F s‖ ≤ _
  rw [hEq hs]
  simp only [hG_def, norm_mul]
  have hV0 : (0 : ℝ) < V := by exact_mod_cast hV
  have hmel : ‖mellin T (-s)‖ ≤ 2 * B * (V : ℝ) ^ (-s.re) / s.re := by
    simp only [mellin]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Set.Ioi_subset_Ioi hV0.le)]
    swap
    · intro t ht
      simp only [Set.mem_sdiff, Set.mem_Ioi, not_lt] at ht
      rw [hT_zero t (by linarith), smul_zero]
    have hint : IntegrableOn (fun t : ℝ ↦ 2 * B * t ^ (-s.re - 1)) (Set.Ioi (V : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hV0).const_mul _
    refine (norm_integral_le_of_norm_le hint ?_).trans ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
      have ht0 : (0 : ℝ) < t := hV0.trans ht
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, mul_comm]
      have : (-s - 1).re = -s.re - 1 := by simp
      rw [this]
      exact mul_le_mul_of_nonneg_right (hT_bound t) (Real.rpow_nonneg ht0.le _)
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hV0]
      have : -s.re - 1 + 1 = -s.re := by ring
      rw [this]
      apply le_of_eq
      field_simp
  calc ‖s‖ * ‖mellin T (-s)‖ ≤ ‖s‖ * (2 * B * (V : ℝ) ^ (-s.re) / s.re) :=
        mul_le_mul_of_nonneg_left hmel (norm_nonneg _)
    _ = _ := by ring

end HoltzRH.LApprox

end AnalyticPart

namespace HoltzRH.LApprox
open GRHLean

open _root_.ArithmeticFunction _root_.DirichletCharacter _root_.Complex _root_.Set _root_.Filter _root_.MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Nat _root_.Set.Nat _root_.Filter.Nat _root_.Topology _root_.ComplexOrder _root_.AnalyticOnNhd _root_.Real _root_.GRHLean.Calc

section copied
variable {N : ℕ} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

lemma quadTwist_apply (n : ℤ) : quadTwist χ d n = χ n * legendreSym d n :=
  show _ = _ * (chiK d).ringHomComp (algebraMap ..) n by  grind [quadTwist, MulChar.mul_apply,
  changeLevel_eq_cast_of_dvd', apply_eq_zero_iff, IsCoprime.mul_right]

lemma quadTwist_ne_one (hd : d ≠ 2) (h : N.Coprime d) : quadTwist χ d ≠ 1 :=
  (quadraticChar_exists_neg_one (ZMod.ringChar_zmod_n d ▸ hd)).elim fun a _ e ↦ (chineseRemainder
  h 1 a.val).rec fun n _ ↦ by obtain := quadTwist_apply χ d n, (quadTwist χ d).mul_apply 1 n
                              simp_all [legendreSym, ← ZMod.natCast_eq_natCast_iff, neg_eq_self]
end copied

end HoltzRH.LApprox

namespace HoltzRH.LApprox
open Finset GRHLean

/-- The Legendre symbol modulo `d` as a complex Dirichlet character. -/
noncomputable def lam (d : ℕ) [Fact d.Prime] : DirichletCharacter ℂ d :=
  (quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)

variable (d : ℕ) [Fact d.Prime]

lemma lam_apply (a : ZMod d) : lam d a = ((quadraticChar (ZMod d) a : ℤ) : ℂ) := rfl

lemma lam_ne_one (hd : d ≠ 2) : lam d ≠ 1 := by
  intro h
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod d) (by rwa [ZMod.ringChar_zmod_n])
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have := congrArg (fun χ : DirichletCharacter ℂ d ↦ χ a) h
  simp only [lam_apply, ha, MulChar.one_apply (Ne.isUnit ha0)] at this
  norm_num at this

lemma lam_primitive (hd : d ≠ 2) : (lam d).IsPrimitive := by
  have : NeZero d := ⟨(Fact.out : d.Prime).ne_zero⟩
  rw [DirichletCharacter.isPrimitive_def]
  rcases (Fact.out : d.Prime).eq_one_or_self_of_dvd _ (lam d).conductor_dvd_level with h | h
  · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.2 h) (lam_ne_one d hd)
  · exact h

lemma lam_shift_bound (hd : d ≠ 2) (c K : ℕ) :
    ‖∑ k ∈ range K, lam d ((c + k : ℕ) : ZMod d)‖ ≤ 2 * (Real.sqrt d * (1 + Real.log d)) := by
  have : NeZero d := ⟨(Fact.out : d.Prime).ne_zero⟩
  have hpv := fun t ↦ CharacterSums.polya_vinogradov (lam d) (lam_primitive d hd) (Fact.out : d.Prime).two_le t
  have h := sum_range_add (fun m : ℕ ↦ lam d (m : ZMod d)) c K
  have : ∑ k ∈ range K, lam d ((c + k : ℕ) : ZMod d) =
      ∑ m ∈ range (c + K), lam d (m : ZMod d) - ∑ m ∈ range c, lam d (m : ZMod d) := by
    rw [h]; ring
  rw [this]
  refine (norm_sub_le _ _).trans ?_
  linarith [hpv (c + K), hpv c]

lemma sum_range_mul_eq (f : ℕ → ℂ) (q K : ℕ) :
    ∑ n ∈ range (q * K), f n = ∑ a ∈ range q, ∑ k ∈ range K, f (q * k + a) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ, sum_range_add, ih, ← sum_add_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [sum_range_succ]

lemma quadTwist_natCast {N : ℕ} (ψ : DirichletCharacter ℂ N) (n : ℕ) :
    quadTwist ψ d (n : ZMod (N * d)) = ψ (n : ZMod N) * lam d (n : ZMod d) := by
  have := quadTwist_apply ψ d (n : ℤ)
  simp only [Int.cast_natCast] at this
  rw [this, lam_apply, legendreSym, Int.cast_natCast]
  congr
  exact Subsingleton.elim _ _

theorem charsum_bound {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) (hd2 : d ≠ 2)
    (hcop : N.Coprime d) (m : ℕ) :
    ‖∑ n ∈ range m, quadTwist ψ d (n : ZMod (N * d))‖ ≤
      N * (2 * (Real.sqrt d * (1 + Real.log d))) + N := by
  have hN0 : (N : ZMod d) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact (Fact.out : d.Prime).one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop.symm h)
  simp_rw [quadTwist_natCast]
  rw [← Nat.div_add_mod m N, sum_range_add, sum_range_mul_eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ a ∈ range N, ‖∑ k ∈ range (m / N),
            ψ ((N * k + a : ℕ) : ZMod N) * lam d ((N * k + a : ℕ) : ZMod d)‖
        ≤ ∑ a ∈ range N, 2 * (Real.sqrt d * (1 + Real.log d)) := by
          refine sum_le_sum fun a _ ↦ ?_
          set c : ℕ := ((N : ZMod d)⁻¹ * a).val
          have hk : ∀ k : ℕ, ψ ((N * k + a : ℕ) : ZMod N) * lam d ((N * k + a : ℕ) : ZMod d) =
              (ψ (a : ZMod N) * lam d (N : ZMod d)) * lam d ((c + k : ℕ) : ZMod d) := by
            intro k
            have h1 : ((N * k + a : ℕ) : ZMod N) = (a : ZMod N) := by
              push_cast; rw [ZMod.natCast_self, zero_mul, zero_add]
            have h2 : ((N * k + a : ℕ) : ZMod d) = (N : ZMod d) * ((c + k : ℕ) : ZMod d) := by
              push_cast
              rw [ZMod.natCast_zmod_val, mul_add, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
              ring
            rw [h1, h2, map_mul]; ring
          simp_rw [hk, ← mul_sum, norm_mul]
          have h1 := DirichletCharacter.norm_le_one ψ (a : ZMod N)
          have h2 := DirichletCharacter.norm_le_one (lam d) (N : ZMod d)
          have h3 := lam_shift_bound d hd2 c (m / N)
          have h4 : 0 ≤ ‖∑ k ∈ range (m / N), lam d ((c + k : ℕ) : ZMod d)‖ := norm_nonneg _
          calc ‖ψ (a : ZMod N)‖ * ‖lam d (N : ZMod d)‖ *
                ‖∑ k ∈ range (m / N), lam d ((c + k : ℕ) : ZMod d)‖
              ≤ 1 * 1 * ‖∑ k ∈ range (m / N), lam d ((c + k : ℕ) : ZMod d)‖ := by
                gcongr
            _ ≤ _ := by rw [one_mul, one_mul]; exact h3
      _ = N * (2 * (Real.sqrt d * (1 + Real.log d))) := by simp
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ range (m % N), ‖ψ ((N * (m / N) + i : ℕ) : ZMod N) *
            lam d ((N * (m / N) + i : ℕ) : ZMod d)‖
        ≤ ∑ i ∈ range (m % N), (1 : ℝ) := by
          refine sum_le_sum fun i _ ↦ ?_
          rw [norm_mul]
          have h1 := DirichletCharacter.norm_le_one ψ ((N * (m / N) + i : ℕ) : ZMod N)
          have h2 := DirichletCharacter.norm_le_one (lam d) ((N * (m / N) + i : ℕ) : ZMod d)
          nlinarith [norm_nonneg (ψ ((N * (m / N) + i : ℕ) : ZMod N)),
            norm_nonneg (lam d ((N * (m / N) + i : ℕ) : ZMod d))]
      _ ≤ N := by
          simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
          exact_mod_cast (Nat.mod_lt m (NeZero.pos N)).le

end HoltzRH.LApprox

namespace HoltzRH
open Finset

lemma LApprox.admissible_facts {d : ℕ} (hd : IsAdmissible d) :
    9239 ≤ d ∧ d ≠ 2 ∧ Q.Coprime d := by
  have h2 : d % 18480 = 9239 := hd.2
  have h9 : 9239 ≤ d := h2 ▸ Nat.mod_le d 18480
  refine ⟨h9, by omega, ?_⟩
  refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hd.1).2 ?_)
  rintro ⟨k, hk⟩
  change 18480 = d * k at hk
  have hk2 : k ≤ 2 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  interval_cases k <;> omega

theorem _root_.solution :
    ∃ C : ℝ, ∀ (d : ℕ) (hd : IsAdmissible d) (ψ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re →
      ∀ V : ℕ, 1 ≤ V →
        ‖(haveI : Fact d.Prime := ⟨hd.1⟩; haveI : NeZero d := ⟨hd.1.ne_zero⟩;
            DirichletCharacter.LFunction (GRHLean.quadTwist ψ d) s -
              ∑ n ∈ Icc 1 V, GRHLean.quadTwist ψ d (n : ZMod (Q * d)) * (n : ℂ) ^ (-s))‖
          ≤ C * Real.sqrt d * Real.log d * (1 + ‖s‖ / s.re) * (V : ℝ) ^ (-s.re) := by
  refine ⟨10 * Q, ?_⟩
  intro d hd ψ s hs V hV
  obtain ⟨h9, hd2, hcop⟩ := LApprox.admissible_facts hd
  have : Fact d.Prime := ⟨hd.1⟩
  have : NeZero d := ⟨hd.1.ne_zero⟩
  have hξ := LApprox.quadTwist_ne_one ψ d hd2 hcop
  have hmain := LApprox.tail_bound (GRHLean.quadTwist ψ d) hξ _
    (LApprox.charsum_bound d ψ hd2 hcop) hs hV
  refine hmain.trans ?_
  have hL : 1 ≤ Real.log d := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h1 := Real.exp_one_lt_d9
    have h2 : (9239 : ℝ) ≤ d := by exact_mod_cast h9
    have h3 : (2.7182818286 : ℝ) ≤ 9239 := by norm_num
    linarith
  have hr : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ d))
  have hVpos : 0 ≤ (V : ℝ) ^ (-s.re) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsn : 0 ≤ ‖s‖ / s.re := div_nonneg (norm_nonneg _) hs.le
  have hQ : (0 : ℝ) ≤ (Q : ℝ) := by positivity
  have h1 : Real.sqrt d ≤ Real.sqrt d * Real.log d := by nlinarith
  have h2 : 1 ≤ Real.sqrt d * Real.log d := by nlinarith
  have hB0 : 0 ≤ 2 * ((Q : ℝ) * (2 * (Real.sqrt d * (1 + Real.log d))) + Q) := by positivity
  have hB : 2 * ((Q : ℝ) * (2 * (Real.sqrt d * (1 + Real.log d))) + Q) ≤
      10 * Q * Real.sqrt d * Real.log d := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hQ, mul_le_mul_of_nonneg_left h2 hQ]
  calc ‖s‖ * (2 * ((Q : ℝ) * (2 * (Real.sqrt d * (1 + Real.log d))) + Q)) * (V : ℝ) ^ (-s.re)
          / s.re
        = 2 * ((Q : ℝ) * (2 * (Real.sqrt d * (1 + Real.log d))) + Q) * (‖s‖ / s.re) *
          (V : ℝ) ^ (-s.re) := by ring
    _ ≤ 2 * ((Q : ℝ) * (2 * (Real.sqrt d * (1 + Real.log d))) + Q) * (1 + ‖s‖ / s.re) *
          (V : ℝ) ^ (-s.re) := by gcongr; linarith
    _ ≤ 10 * Q * Real.sqrt d * Real.log d * (1 + ‖s‖ / s.re) * (V : ℝ) ^ (-s.re) := by
          gcongr

end HoltzRH
