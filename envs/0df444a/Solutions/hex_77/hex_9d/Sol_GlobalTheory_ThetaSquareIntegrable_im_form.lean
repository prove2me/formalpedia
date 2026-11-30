-- Prove2me | solution 1 for GlobalTheory.ThetaSquareIntegrable.im_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:33:35.674317+00:00
-- url     : https://prove2.me/submissions/bbd297bc-a6c7-4292-9500-aff8b9b41998

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExpMulThetaCharAutomorphy
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFundamentalDomainMeanNormSqThetaChar
import Definitions.hex_98.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaCharHalfDifferentiableNeZeroFamilies
import Definitions.hex_49.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaL2OfAnalyticGenerator
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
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
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries Matrix Topology
open GlobalTheory GlobalTheory.ThetaSquareIntegrable
namespace GlobalTheory.ThetaSquareIntegrable
theorem _root_.solution {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hs : τ.IsSymm) (hp : (τ.map Complex.im).PosDef)
    (m n m' n' : Fin g → ℤ) :
    (((fun i => (m i : ℂ)) + τ *ᵥ (fun i => (n i : ℂ))) ⬝ᵥ
      ((τ.map Complex.im)⁻¹).map (fun x : ℝ => (x : ℂ)) *ᵥ
        star ((fun i => (m' i : ℂ)) + τ *ᵥ (fun i => (n' i : ℂ)))).im =
      -∑ i, ((m i : ℝ) * n' i - n i * m' i) := by
  set Y := τ.map Complex.im with hY
  set X := τ.map Complex.re with hX
  have hXs : X.IsSymm := hs.map _
  have hYs : Y.IsSymm := hs.map _
  have hu : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det _).1 hp.isUnit
  have gen : ∀ u v : Fin g → ℂ, (u ⬝ᵥ (Y⁻¹).map (fun x : ℝ => (x : ℂ)) *ᵥ star v).im =
      (fun i => (u i).im) ⬝ᵥ Y⁻¹ *ᵥ (fun i => (v i).re) - (fun i => (u i).re) ⬝ᵥ Y⁻¹ *ᵥ (fun i => (v i).im) := by
    intro u v
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.im_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp
    ring
  have him : ∀ m n : Fin g → ℤ, (fun i => (((fun i => (m i : ℂ)) + τ *ᵥ (fun i => (n i : ℂ))) i).im) =
      Y *ᵥ (fun i => (n i : ℝ)) := by
    intro m n; funext i; simp [Matrix.mulVec, dotProduct, hY]
  have hre : ∀ m n : Fin g → ℤ, (fun i => (((fun i => (m i : ℂ)) + τ *ᵥ (fun i => (n i : ℂ))) i).re) =
      (fun i => (m i : ℝ)) + X *ᵥ (fun i => (n i : ℝ)) := by
    intro m n; funext i; simp [Matrix.mulVec, dotProduct, hX]
  have sd : ∀ {M : Matrix (Fin g) (Fin g) ℝ}, M.IsSymm → ∀ u v : Fin g → ℝ, u ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ u := by
    intro M hM u v
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  rw [gen, him, him, hre, hre, sd hYs.inv (Y *ᵥ _), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec, Matrix.one_mulVec, add_dotProduct, add_dotProduct,
    dotProduct_comm (X *ᵥ _), dotProduct_comm (X *ᵥ _), sd hXs]
  simp only [dotProduct, Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun i _ => mul_comm (n i : ℝ) (m' i : ℝ)]
  ring
end GlobalTheory.ThetaSquareIntegrable
