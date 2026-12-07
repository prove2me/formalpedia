-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2Factorization.NormWth.norm_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:52:27.769647+00:00
-- url     : https://prove2.me/submissions/e22dc83d-af11-43f8-8737-8dd73ca60498

import Mathlib
import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_b7.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePowerWeightUnits
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_07.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormRealWhittakerTorusLe
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.NormWth
namespace GlobalTheory.CompanionTheory.GL2Factorization.NormWth
theorem _root_.solution (m : ℕ) (A B p q r u d : ℝ) (hB : B ≠ 0)
    (h00 : p * p + q * q = 1) (h11 : r * r + u * u = 1) (h01 : p * r + q * u = 0)
    (hd : d = A * B * B * (p * u - q * r)) (hpos : 0 < d) :
    ‖((d : ℝ) : ℂ) ^ ((m : ℂ) / 2) *
        (((B * u : ℝ) : ℂ) + Complex.I * ((B * r : ℝ) : ℂ)) ^ (-(m : ℤ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((A * B * q : ℝ) : ℂ) + Complex.I * ((A * B * p : ℝ) : ℂ)) /
            (((B * u : ℝ) : ℂ) + Complex.I * ((B * r : ℝ) : ℂ))))‖ =
      |A| ^ ((m : ℝ) / 2) * Real.exp (-(2 * Real.pi * |A|)) := by
  set D : ℝ := p * u - q * r with hD
  have hD2 : D * D = 1 := by
    rw [hD]; linear_combination (r * r + u * u) * h00 + h11 - (p * r + q * u) * h01
  have hp : p = D * u := by
    rw [hD]; linear_combination (-p) * h11 + r * h01
  have hq : q = -(D * r) := by
    rw [hD]; linear_combination u * h01 - q * h11
  have hBB : 0 < B * B := mul_self_pos.2 hB
  have hAD : 0 < A * D := by
    have h : 0 < (A * D) * (B * B) := by rw [hd] at hpos; linarith [hpos, (by ring : A * B * B * D = (A * D) * (B * B))]
    by_contra hn
    nlinarith [not_lt.1 hn, hBB]
  have ht : A * D = |A| := by
    have h1 : (D - 1) * (D + 1) = 0 := by linear_combination hD2
    rcases mul_eq_zero.1 h1 with h | h
    · have hD1 : D = 1 := by linarith
      rw [hD1, mul_one] at hAD ⊢
      exact (abs_of_pos hAD).symm
    · have hD1 : D = -1 := by linarith
      rw [hD1] at hAD ⊢
      have : A < 0 := by linarith
      rw [abs_of_neg this]; ring
  set t : ℝ := |A| with htdef
  have htpos : 0 < t := ht ▸ hAD
  have hdt : d = t * (B * B) := by rw [hd, ← ht]; ring
  set z : ℂ := (u : ℂ) + (r : ℂ) * Complex.I with hz
  have hz1 : ‖z‖ = 1 := by
    have h : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, hz, Complex.normSq_add_mul_I]; linarith [h11, sq u, sq r]
    have h0 := norm_nonneg z
    nlinarith
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz1; exact zero_ne_one hz1
  have hBc : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hB
  have hx : ((B * u : ℝ) : ℂ) + Complex.I * ((B * r : ℝ) : ℂ) = (B : ℂ) * z := by
    rw [hz]; push_cast; ring
  have hy : ((A * B * q : ℝ) : ℂ) + Complex.I * ((A * B * p : ℝ) : ℂ) =
      (B : ℂ) * z * (Complex.I * (t : ℂ)) := by
    rw [hz, ← ht, hp, hq]
    push_cast
    linear_combination (-((A : ℂ) * B * D * r)) * Complex.I_sq
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (t : ℂ)) =
      ((-(2 * Real.pi * t) : ℝ) : ℂ) := by
    push_cast
    linear_combination (2 * (Real.pi : ℂ) * t) * Complex.I_sq
  rw [hx, hy, mul_div_cancel_left₀ _ (mul_ne_zero hBc hz0), hexp, norm_mul, norm_mul,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    norm_zpow, norm_mul, hz1, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hm : ((m : ℂ) / 2) = (((m : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hm, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.ofReal_re, hdt,
    Real.mul_rpow htpos.le hBB.le]
  have hab : 0 < |B| := abs_pos.2 hB
  have hB2 : (B * B) ^ ((m : ℝ) / 2) = |B| ^ m := by
    rw [← abs_mul_self B, abs_mul, ← sq, ← Real.rpow_natCast |B| 2, ← Real.rpow_mul hab.le,
      ← Real.rpow_natCast |B| m]
    congr 1
    push_cast
    ring
  rw [hB2, _root_.zpow_neg, zpow_natCast]
  have : |B| ^ m ≠ 0 := (pow_pos hab m).ne'
  field_simp
end GlobalTheory.CompanionTheory.GL2Factorization.NormWth
