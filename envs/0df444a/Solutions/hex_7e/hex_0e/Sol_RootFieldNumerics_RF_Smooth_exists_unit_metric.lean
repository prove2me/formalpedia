-- Prove2me | solution 1 for RootFieldNumerics.RF.Smooth.exists_unit_metric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:41:05.388449+00:00
-- url     : https://prove2.me/submissions/dbe95c56-0f2e-4e9d-ad07-d780e639611e

import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_50.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceWeightConjInvariantStatement
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_ba.hex_ba.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsUnitMetric
import Theorems.hex_4f.hex_09.Thm_RootFieldNumerics_RF_Smooth_evC_mul
import Theorems.hex_30.hex_ab.Thm_RootFieldNumerics_RF_Smooth_blk_pos
import Theorems.hex_29.hex_86.Thm_RootFieldNumerics_RF_Smooth_blk_smul
import Theorems.hex_20.hex_91.Thm_RootFieldNumerics_RF_Smooth_blk_conj
import Theorems.hex_02.hex_fe.Thm_RootFieldNumerics_RF_Smooth_contDiff_blk
import Theorems.hex_10.hex_34.Thm_RootFieldNumerics_RF_Smooth_nu_smul
import Theorems.hex_72.hex_7d.Thm_RootFieldNumerics_RF_Smooth_nu_conj
import Theorems.hex_c9.hex_d1.Thm_RootFieldNumerics_RF_Smooth_nu_nonneg
import Theorems.hex_32.hex_de.Thm_RootFieldNumerics_RF_Smooth_nu_pos
import Theorems.hex_2b.hex_43.Thm_RootFieldNumerics_RF_Smooth_contDiffOn_nu
import Theorems.hex_f3.hex_cb.Thm_RootFieldNumerics_RF_Smooth_exists_finset
import Theorems.hex_2e.hex_42.Thm_RootFieldNumerics_RF_Smooth_cross
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
namespace RootFieldNumerics.RF.Smooth
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {Ω : Type} [Field Ω]
private theorem sq_zpow_lemma_4 (x : ℝ) (hx : x ≠ 0) (n : ℤ) :
    (x ^ 2) ^ n.toNat / (x ^ 2) ^ (-n).toNat = (x ^ n) ^ 2 := by
  rcases le_total 0 n with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have : (-(m : ℤ)).toNat = 0 := by omega
    rw [this, Int.toNat_natCast, zpow_natCast, pow_zero, div_one, ← pow_mul, ← pow_mul, mul_comm]
  · obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat h0
    subst hm
    have : (-(m : ℤ)).toNat = 0 := by omega
    rw [this, neg_neg, Int.toNat_natCast, zpow_neg, zpow_natCast, pow_zero, one_div, inv_pow,
      ← pow_mul, ← pow_mul, mul_comm]
end RootFieldNumerics.RF.Smooth
end
end

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
open RootFieldNumerics RootFieldNumerics.RF RootFieldNumerics.RF.Smooth
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {Ω : Type} [Field Ω]
namespace RootFieldNumerics.RF.Smooth
theorem _root_.solution (y : (Σ k, J k) → Ω) (a : K → ℤ) (c₀ : Ω)
    (hloc : ∀ w : (Σ k, J k) → ℂ, (∀ k, ∃ i, w ⟨k, i⟩ ≠ 0) →
      ∃ g h dg dh, Pres y a c₀ g h dg dh ∧ evC w g ≠ 0 ∧ evC w h ≠ 0) :
    ∃ A : HermLine J, A.a = a ∧ IsSmoothHerm A ∧ IsConjInvariantH A ∧
      ∀ w ∈ mcPts (mCoordIdeal y), ∀ g h dg dh, Pres y a c₀ g h dg dh → ‖evC w g‖ = A.h w * ‖evC w h‖ := by
  classical
  choose g h dg dh hP hg hh using
    fun w : {w : (Σ k, J k) → ℂ // ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0} => hloc w.1 w.2
  obtain ⟨s, hs⟩ := exists_finset (fun w : {w : (Σ k, J k) → ℂ // ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0} => w.1)
    (fun t => g t * h t) (fun t => by rw [evC_mul]; exact mul_ne_zero (hg t) (hh t))
  obtain ⟨N, hN⟩ : ∃ N : ((Σ k, J k) → ℂ) → ℝ,
      N = fun w => ∑ t ∈ s, nu (g t) (dg t) w * nu (h t) (dh t) w := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ((Σ k, J k) → ℂ) → ℝ,
      D = fun w => ∑ t ∈ s, nu (h t) (dh t) w ^ 2 := ⟨_, rfl⟩
  obtain ⟨Zp, hZp⟩ : ∃ Zp : ((Σ k, J k) → ℂ) → ℝ,
      Zp = fun w => ∏ k, blk k w ^ (a k).toNat := ⟨_, rfl⟩
  obtain ⟨Zm, hZm⟩ : ∃ Zm : ((Σ k, J k) → ℂ) → ℝ,
      Zm = fun w => ∏ k, blk k w ^ (-a k).toNat := ⟨_, rfl⟩
  have hpos : ∀ w : (Σ k, J k) → ℂ, (∀ k, ∃ i, w ⟨k, i⟩ ≠ 0) →
      0 < N w ∧ 0 < D w ∧ 0 < Zp w ∧ 0 < Zm w := by
    intro w hw
    obtain ⟨t, ht, hne⟩ := hs ⟨w, hw⟩
    rw [evC_mul] at hne
    have hgt := left_ne_zero_of_mul hne
    have hht := right_ne_zero_of_mul hne
    subst hN hD hZp hZm
    refine ⟨?_, ?_, Finset.prod_pos fun k _ => pow_pos (blk_pos hw k) _,
      Finset.prod_pos fun k _ => pow_pos (blk_pos hw k) _⟩
    · exact Finset.sum_pos' (fun t _ => mul_nonneg (nu_nonneg _ _ hw) (nu_nonneg _ _ hw))
        ⟨t, ht, mul_pos (nu_pos _ hw hgt) (nu_pos _ hw hht)⟩
    · exact Finset.sum_pos' (fun t _ => sq_nonneg _) ⟨t, ht, pow_pos (nu_pos _ hw hht) 2⟩
  have hsmul : ∀ (c : K → ℂ) (z : (Σ k, J k) → ℂ), (∀ k, c k ≠ 0) →
      Real.sqrt (N (fun p => c p.1 * z p) * Zp (fun p => c p.1 * z p) /
        (D (fun p => c p.1 * z p) * Zm (fun p => c p.1 * z p))) =
      (∏ k, ‖c k‖ ^ a k) * Real.sqrt (N z * Zp z / (D z * Zm z)) := by
    intro c z hc
    have hN' : N (fun p => c p.1 * z p) = N z := by
      subst hN
      exact Finset.sum_congr rfl fun t _ => by
        rw [nu_smul (hP t).1 c hc, nu_smul (hP t).2.1 c hc]
    have hD' : D (fun p => c p.1 * z p) = D z := by
      subst hD
      exact Finset.sum_congr rfl fun t _ => by rw [nu_smul (hP t).2.1 c hc]
    have hZp' : Zp (fun p => c p.1 * z p) = (∏ k, (‖c k‖ ^ 2) ^ (a k).toNat) * Zp z := by
      subst hZp
      simp only [blk_smul, mul_pow, Finset.prod_mul_distrib]
    have hZm' : Zm (fun p => c p.1 * z p) = (∏ k, (‖c k‖ ^ 2) ^ (-a k).toNat) * Zm z := by
      subst hZm
      simp only [blk_smul, mul_pow, Finset.prod_mul_distrib]
    have hu : (∏ k, (‖c k‖ ^ 2) ^ (a k).toNat) / ∏ k, (‖c k‖ ^ 2) ^ (-a k).toNat =
        (∏ k, ‖c k‖ ^ a k) ^ 2 := by
      rw [← Finset.prod_div_distrib, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun k _ => sq_zpow_lemma_4 _ (norm_ne_zero_iff.2 (hc k)) _
    rw [hN', hD', hZp', hZm']
    have e1 : N z * ((∏ k, (‖c k‖ ^ 2) ^ (a k).toNat) * Zp z) /
        (D z * ((∏ k, (‖c k‖ ^ 2) ^ (-a k).toNat) * Zm z)) =
        ((∏ k, (‖c k‖ ^ 2) ^ (a k).toNat) / ∏ k, (‖c k‖ ^ 2) ^ (-a k).toNat) *
          (N z * Zp z / (D z * Zm z)) := by ring
    rw [e1, hu, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Finset.prod_nonneg fun k _ => zpow_nonneg (norm_nonneg _) _)]
  have hconj : ∀ z : (Σ k, J k) → ℂ,
      Real.sqrt (N (fun p => (starRingEnd ℂ) (z p)) * Zp (fun p => (starRingEnd ℂ) (z p)) /
        (D (fun p => (starRingEnd ℂ) (z p)) * Zm (fun p => (starRingEnd ℂ) (z p)))) =
      Real.sqrt (N z * Zp z / (D z * Zm z)) := by
    intro z
    subst hN hD hZp hZm
    simp only [nu_conj, blk_conj]
  have hsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun w => Real.sqrt (N w * Zp w / (D w * Zm w))) {w | ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0} := by
    have cN : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) N {w | ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0} := by
      subst hN
      exact ContDiffOn.sum fun t _ => (contDiffOn_nu _ _).mul (contDiffOn_nu _ _)
    have cD : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) D {w | ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0} := by
      subst hD
      exact ContDiffOn.sum fun t _ => (contDiffOn_nu _ _).pow 2
    have cZp : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Zp {w | ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0} := by
      subst hZp
      exact (contDiff_prod fun k _ => (contDiff_blk k).pow _).contDiffOn
    have cZm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Zm {w | ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0} := by
      subst hZm
      exact (contDiff_prod fun k _ => (contDiff_blk k).pow _).contDiffOn
    refine ((cN.mul cZp).div (cD.mul cZm) fun w hw =>
      (mul_pos (hpos w hw).2.1 (hpos w hw).2.2.2).ne').sqrt fun w hw => ?_
    have := hpos w hw
    exact (div_pos (mul_pos this.1 this.2.2.1) (mul_pos this.2.1 this.2.2.2)).ne'
  refine ⟨⟨a, fun w => Real.sqrt (N w * Zp w / (D w * Zm w)), fun z hz => ?_,
    fun c z hc => hsmul c z hc⟩, rfl, hsm, hconj, ?_⟩
  · have := hpos z hz
    exact Real.sqrt_pos.2 (div_pos (mul_pos this.1 this.2.2.1) (mul_pos this.2.1 this.2.2.2))
  intro w hw g0 h0 dg0 dh0 H0
  have hw1 := hw.1
  obtain ⟨t0, ht0, hne0⟩ := hs ⟨w, hw1⟩
  rw [evC_mul] at hne0
  have hht0 := right_ne_zero_of_mul hne0
  show ‖evC w g0‖ = Real.sqrt (N w * Zp w / (D w * Zm w)) * ‖evC w h0‖
  by_cases hz : evC w h0 = 0
  · have hc := cross H0 (hP ⟨w, hw1⟩) hw
    have hc0 := cross H0 (hP t0) hw
    rw [hz, mul_zero] at hc0
    have : evC w g0 = 0 := (mul_eq_zero.1 hc0).resolve_right hht0
    simp [this, hz]
  have hh0 : ‖evC w h0‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hr : ∀ t, ‖evC w (g t)‖ = ‖evC w g0‖ / ‖evC w h0‖ * ‖evC w (h t)‖ := by
    intro t
    have hc := congrArg norm (cross H0 (hP t) hw)
    simp only [norm_mul] at hc
    rw [div_mul_eq_mul_div, eq_div_iff hh0, ← hc]
  have hpw := hpos w hw1
  have hterm : ∀ t, nu (g t) (dg t) w * nu (h t) (dh t) w * Zp w =
      (‖evC w g0‖ / ‖evC w h0‖) ^ 2 * Zm w * nu (h t) (dh t) w ^ 2 := by
    intro t
    have hdeg : (∏ k, blk k w ^ dg t k) = (∏ k, blk k w ^ dh t k) * Zp w / Zm w := by
      rw [eq_div_iff hpw.2.2.2.ne']
      subst hZp hZm
      simp only [← Finset.prod_mul_distrib, ← pow_add]
      refine Finset.prod_congr rfl fun k _ => ?_
      congr 1
      have := (hP t).2.2.1 k
      omega
    have hB : (∏ k, blk k w ^ dh t k) ≠ 0 :=
      (Finset.prod_pos fun k _ => pow_pos (blk_pos hw1 k) _).ne'
    unfold nu
    rw [hr t, hdeg]
    have hZm0 := hpw.2.2.2.ne'
    have hZp0 := hpw.2.2.1.ne'
    field_simp
  have hND : N w * Zp w = (‖evC w g0‖ / ‖evC w h0‖) ^ 2 * Zm w * D w := by
    subst hN hD
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => hterm t
  rw [hND, show (‖evC w g0‖ / ‖evC w h0‖) ^ 2 * Zm w * D w / (D w * Zm w) =
      (‖evC w g0‖ / ‖evC w h0‖) ^ 2 by field_simp [hpw.2.1.ne', hpw.2.2.2.ne'],
    Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _)), div_mul_cancel₀ _ hh0]
end RootFieldNumerics.RF.Smooth
