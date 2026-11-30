-- Prove2me | solution 1 for GlobalTheory.LetterDenom.exists_map_eq_of_constantCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:17:49.132912+00:00
-- url     : https://prove2.me/submissions/8cbbf975-83c7-4d4b-9e7e-4b6a2f0d34f1

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_8b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLetterRingOverDVRPolynomialDenominators
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LetterDenom
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
variable {σ R L : Type*} [CommRing R] [CommRing L]
namespace GlobalTheory.LetterDenom
theorem _root_.solution (φ : R →+* L) (A G : MvPolynomial σ R) (P : MvPolynomial σ L)
    (hA : MvPolynomial.constantCoeff A = 1)
    (h : MvPolynomial.map φ A * P = MvPolynomial.map φ G) : ∃ Q, MvPolynomial.map φ Q = P := by
  classical
  have hcoe : ∀ B : MvPolynomial σ R, ((MvPolynomial.map φ B : MvPolynomial σ L) : MvPowerSeries σ L) =
      MvPowerSeries.map φ (B : MvPowerSeries σ R) := by
    intro B
    ext m
    simp [MvPolynomial.coeff_map]
  have hu : (A : MvPowerSeries σ R) * MvPowerSeries.invOfUnit (A : MvPowerSeries σ R) 1 = 1 := by
    apply MvPowerSeries.mul_invOfUnit
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]
    simpa [MvPolynomial.constantCoeff_eq] using hA
  have hP : (P : MvPowerSeries σ L) =
      MvPowerSeries.map φ (MvPowerSeries.invOfUnit (A : MvPowerSeries σ R) 1 * (G : MvPowerSeries σ R)) := by
    rw [map_mul, ← hcoe G, ← h, MvPolynomial.coe_mul, hcoe A, ← mul_assoc, ← map_mul, mul_comm _ (A : MvPowerSeries σ R), hu,
      map_one, one_mul]
  have hc : ∀ m, ∃ r, φ r = P.coeff m := by
    intro m
    rw [← MvPolynomial.coeff_coe, hP, MvPowerSeries.coeff_map]
    exact ⟨_, rfl⟩
  choose r hr using hc
  refine ⟨∑ m ∈ P.support, MvPolynomial.monomial m (r m), ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.map_monomial, hr]
end GlobalTheory.LetterDenom
