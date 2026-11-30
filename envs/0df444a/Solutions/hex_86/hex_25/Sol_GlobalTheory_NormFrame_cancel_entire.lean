-- Prove2me | solution 1 for GlobalTheory.NormFrame.cancel_entire
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:16:03.444012+00:00
-- url     : https://prove2.me/submissions/6ab3c478-ba48-4365-b153-2d2faa2bf7d1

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
import Theorems.hex_d1.hex_28.Thm_GlobalTheory_NormFrame_eq_zero_of_eventually
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono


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
theorem _root_.solution {g : ℕ} {θ f f' : (Fin g → ℂ) → ℂ} (hθ : Differentiable ℂ θ) (hne : ∃ w, θ w ≠ 0)
    {O : Set (Fin g → ℂ)} (hO : IsOpen O) (hf : ContinuousOn f O) (hf' : ContinuousOn f' O)
    (h : ∀ z ∈ O, θ z * f z = θ z * f' z) : ∀ z ∈ O, f z = f' z := by
  intro z hz
  by_contra hc
  obtain ⟨w, hw⟩ := hne
  apply hw
  apply eq_zero_of_eventually hθ (z := z)
  have h1 : ∀ᶠ w in nhds z, f w ≠ f' w :=
    (((hf.continuousAt (hO.mem_nhds hz)).sub (hf'.continuousAt (hO.mem_nhds hz))).eventually_ne
      (sub_ne_zero.2 hc)).mono fun _ h => sub_ne_zero.1 h
  filter_upwards [h1, hO.mem_nhds hz] with w h1 h2
  by_contra h3
  exact h1 (mul_left_cancel₀ h3 (h w h2))
end GlobalTheory.NormFrame
