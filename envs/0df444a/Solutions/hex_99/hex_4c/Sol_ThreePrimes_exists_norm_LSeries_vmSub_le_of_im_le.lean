-- Prove2me | solution 1 for ThreePrimes.exists_norm_LSeries_vmSub_le_of_im_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:24:09.326742+00:00
-- url     : https://prove2.me/submissions/0744087d-692d-4586-a24d-231000bc9ac7

import Mathlib
import Definitions.hex_15.hex_b0.Def_TP_ThreePrimes_MajorArcs
import Definitions.hex_5c.hex_46.Def_TP_ThreePrimes_ZetaPole
import Theorems.hex_04.hex_0f.Thm_ThreePrimes_poleB_eq_LSeries

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem E_nonneg (x q : ℕ) : 0 ≤ E x q :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- The sum defining `EH(θ)` is monotone in `θ` (for `x ≥ 1`). -/
theorem sum_E_mono {θ θ' : ℝ} (h : θ' ≤ θ) {x : ℕ} (hx : 1 ≤ x) :
    ∑ q ∈ Icc 1 ⌊(x : ℝ) ^ θ'⌋₊, E x q ≤ ∑ q ∈ Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q := by
  refine sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ ↦ E_nonneg x q
  refine Icc_subset_Icc_right (Nat.floor_le_floor ?_)
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) h

/-- `EH(θ)` implies `EH(θ')` for every `θ' ≤ θ`. -/
theorem EHLevel.mono {θ θ' : ℝ} (h : θ' ≤ θ) (hθ : EHLevel θ) : EHLevel θ' := by
  intro A hA
  obtain ⟨C, hC, hb⟩ := hθ A hA
  exact ⟨C, hC, fun x hx ↦ (sum_E_mono h (by omega)).trans (hb x hx)⟩

theorem EPsi_nonneg (x : ℝ) (q : ℕ) : 0 ≤ EPsi x q :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

theorem sum_EPsi_mono {θ θ' : ℝ} (h : θ' ≤ θ) {x : ℝ} (hx : 1 ≤ x) :
    ∑ q ∈ Icc 1 ⌊x ^ θ'⌋₊, EPsi x q ≤ ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPsi x q :=
  sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc_right (Nat.floor_le_floor (rpow_le_rpow_of_exponent_le hx h)))
    fun q _ _ ↦ EPsi_nonneg x q

theorem EHLevelPsi.mono {θ θ' : ℝ} (h : θ' ≤ θ) (hθ : EHLevelPsi θ) : EHLevelPsi θ' := by
  intro A hA
  obtain ⟨C, hC, hb⟩ := hθ A hA
  exact ⟨C, hC, fun x hx ↦ (sum_EPsi_mono h (by linarith)).trans (hb x hx)⟩

end ElliottHalberstam
end

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem ETheta_nonneg (x : ℝ) (q : ℕ) : 0 ≤ ETheta x q :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

end ElliottHalberstam
end

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem EHLevelTheta.mono {θ θ' : ℝ} (h : θ' ≤ θ) (hθ : EHLevelTheta θ) : EHLevelTheta θ' := by
  intro A hA
  obtain ⟨C, hC, hb⟩ := hθ A hA
  refine ⟨C, hC, fun x hx ↦ le_trans ?_ (hb x hx)⟩
  exact sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc_right (Nat.floor_le_floor (rpow_le_rpow_of_exponent_le (by linarith) h)))
    fun q _ _ ↦ ETheta_nonneg x q

end ElliottHalberstam
end

section
open Finset LSeries Filter Topology

open scoped ArithmeticFunction.vonMangoldt

namespace ElliottHalberstam

/-- `(log)^j f` in closed form. -/
theorem logMul_iterate_apply (f : ℕ → ℂ) (j n : ℕ) :
    logMul^[j] f n = ((Real.log n : ℝ) : ℂ) ^ j * f n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', logMul, ih, Complex.natCast_log, pow_succ]; ring

end ElliottHalberstam
end

section
open Complex Filter Topology LSeries

open scoped ArithmeticFunction.vonMangoldt

namespace ThreePrimes

theorem zetaG_of_ne {s : ℂ} (hs : s ≠ 1) : zetaG s = (s - 1) * riemannZeta s :=
  Function.update_of_ne hs _ _

theorem zetaG_one : zetaG 1 = 1 := Function.update_self _ _ _

theorem differentiable_zetaG : Differentiable ℂ zetaG := by
  have h := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (f := zetaG)
    (s := Set.univ) (c := 1) Filter.univ_mem).1 ⟨?_, ?_⟩
  · exact differentiableOn_univ.1 h
  · intro z hz
    have hz1 : z ≠ 1 := hz.2
    apply DifferentiableAt.differentiableWithinAt
    have : zetaG =ᶠ[𝓝 z] fun s ↦ (s - 1) * riemannZeta s := by
      filter_upwards [isOpen_ne.mem_nhds hz1] with w hw using zetaG_of_ne hw
    exact ((differentiableAt_id.sub_const 1).mul
      (differentiableAt_riemannZeta hz1)).congr_of_eventuallyEq this
  · simpa [zetaG, continuousAt_update_same] using riemannZeta_residue_one

theorem zetaG_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : zetaG s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [zetaG_one]; exact one_ne_zero
  · rw [zetaG_of_ne hs1]
    exact mul_ne_zero (sub_ne_zero.2 hs1) (riemannZeta_ne_zero_of_one_le_re hs)

theorem isOpen_zetaGU : IsOpen zetaGU :=
  isOpen_compl_singleton.preimage differentiable_zetaG.continuous

theorem differentiableOn_poleB : DifferentiableOn ℂ poleB zetaGU := by
  have hG := differentiable_zetaG.differentiableOn (s := zetaGU)
  have hdG : DifferentiableOn ℂ (deriv zetaG) zetaGU :=
    (differentiable_zetaG.differentiableOn (s := Set.univ)).deriv isOpen_univ
      |>.mono (Set.subset_univ _)
  have hdsl : DifferentiableOn ℂ (dslope zetaG 1) zetaGU :=
    ((Complex.differentiableOn_dslope Filter.univ_mem).2
      (differentiable_zetaG.differentiableOn)).mono (Set.subset_univ _)
  exact (hdG.neg.div hG fun s hs ↦ hs).sub hdsl

theorem LSeriesSummable_vmSub {s : ℂ} (hs : 1 < s.re) : LSeriesSummable vmSub s := by
  have h1 : LSeriesSummable (fun n ↦ (Λ n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have h2 : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.2 hs
  exact h1.sub h2

theorem abscissaOfAbsConv_vmSub_le : abscissaOfAbsConv vmSub ≤ 1 :=
  abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
    LSeriesSummable_vmSub (by simpa using hy)

theorem logMul_iterate_vmSub (k n : ℕ) :
    logMul^[k] vmSub n = ((Λ n : ℂ) - 1) * ((Real.log n : ℝ) : ℂ) ^ k := by
  rw [ElliottHalberstam.logMul_iterate_apply, vmSub, mul_comm]

/-- `B^{(k)}(s) = (−1)^k ∑ (Λ(n) − 1) (log n)^k n^{-s}` for `Re s > 1`. -/
theorem iteratedDeriv_poleB {s : ℂ} (hs : 1 < s.re) (k : ℕ) :
    iteratedDeriv k poleB s = (-1) ^ k * LSeries (logMul^[k] vmSub) s := by
  have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const continuous_re
  have hev : poleB =ᶠ[𝓝 s] LSeries vmSub := by
    filter_upwards [hopen.mem_nhds hs] with w hw using poleB_eq_LSeries hw
  rw [hev.iteratedDeriv_eq]
  exact LSeries_iteratedDeriv k (lt_of_le_of_lt abscissaOfAbsConv_vmSub_le (by exact_mod_cast hs))

end ThreePrimes
end

open Complex Filter Topology LSeries
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
theorem solution (k : ℕ) (T : ℝ) :
    ∃ C : ℝ, ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → |s.im| ≤ T →
      ‖LSeries (fun n ↦ ((Λ n : ℂ) - 1) * ((Real.log n : ℝ) : ℂ) ^ k) s‖ ≤ C := by
  set K : Set ℂ := Set.Icc (1 : ℝ) 2 ×ℂ Set.Icc (-T) T with hK
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hKU : K ⊆ zetaGU := fun s hs ↦ zetaG_ne_zero (Complex.mem_reProdIm.1 hs).1.1
  have han : AnalyticOnNhd ℂ poleB zetaGU := differentiableOn_poleB.analyticOnNhd isOpen_zetaGU
  have hcont : ContinuousOn (iteratedDeriv k poleB) K := by
    rw [iteratedDeriv_eq_iterate]
    exact ((han.iterated_deriv k).continuousOn).mono hKU
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hcont
  refine ⟨C, fun s hs1 hs2 hsT ↦ ?_⟩
  have hsK : s ∈ K := Complex.mem_reProdIm.2 ⟨⟨hs1.le, hs2⟩, abs_le.1 hsT⟩
  have h := hC s hsK
  rw [iteratedDeriv_poleB hs1, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h
  have hcongr : LSeries (logMul^[k] vmSub) s =
      LSeries (fun n ↦ ((Λ n : ℂ) - 1) * ((Real.log n : ℝ) : ℂ) ^ k) s :=
    LSeries_congr (fun {n} _ ↦ logMul_iterate_vmSub k n) s
  rwa [hcongr] at h
