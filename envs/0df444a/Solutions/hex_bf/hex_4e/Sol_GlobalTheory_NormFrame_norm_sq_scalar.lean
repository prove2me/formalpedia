-- Prove2me | solution 1 for GlobalTheory.NormFrame.norm_sq_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:05:38.690651+00:00
-- url     : https://prove2.me/submissions/2a596d09-8566-433b-89f3-c0b3af25a0f4

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_eb.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NormConst
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_14.hex_fb.Def_Formalism_LocalToGlobal_ProjectiveLattices_RdOrbIntOfLatZ
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_53.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__ExistsNormTensor_9eff20d6b37353d0
import Definitions.hex_39.hex_bd.Def_Development_AbelianVarietyTheory_Statements_HyperbolicHypotheses_HypothesesInhabitedHyperbolic
import Definitions.hex_6f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExpMulThetaCharAutomorphy
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFundamentalDomainMeanNormSqThetaChar
import Definitions.hex_98.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaCharHalfDifferentiableNeZeroFamilies
import Definitions.hex_ac.hex_94.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqOfImHermFormEq
import Definitions.hex_ff.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermEqOfNormalised
import Definitions.hex_ac.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NormalisedPointsSatisfySingleFrame
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Frames GlobalTheory.FrameUnif
open scoped Matrix nonZeroDivisors
open GlobalTheory GlobalTheory.NormFrame
namespace GlobalTheory.NormFrame
theorem _root_.solution {g : ℕ} {κ d : ℂ} {P y : ℝ} (hy : 0 < y) (hd : d ≠ 0)
    (hκ : κ ^ 2 = (Real.sqrt (2 ^ g / P) : ℝ) * d) (hP : (P : ℂ) * (y : ℂ) = ((‖d‖ ^ 2 : ℝ) : ℂ)) :
    ‖κ‖ ^ 2 * (Real.sqrt (2 ^ g * y))⁻¹ = 1 := by
  have hP' : P * y = ‖d‖ ^ 2 := by exact_mod_cast hP
  have hd' : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hP0 : 0 < P := by
    have : 0 < P * y := by rw [hP']; positivity
    exact (mul_pos_iff_of_pos_right hy).1 this
  have h1 : ‖κ‖ ^ 2 = Real.sqrt (2 ^ g / P) * ‖d‖ := by
    rw [← norm_pow, hκ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h2 : Real.sqrt (2 ^ g * y) = Real.sqrt (2 ^ g / P) * ‖d‖ := by
    rw [← Real.sqrt_sq hd'.le, ← Real.sqrt_mul (by positivity), ← hP']
    congr 1
    field_simp
  rw [h1, ← h2]
  exact mul_inv_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne'
end GlobalTheory.NormFrame
