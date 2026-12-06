-- Prove2me | solution 1 for GlobalTheory.AutMult.Model.constEmb_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:47:27.116968+00:00
-- url     : https://prove2.me/submissions/012c8738-a5d8-46e2-a778-2490aea145bb

import Mathlib
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2AutomorphicCharacter
import Theorems.hex_ae.hex_46.Thm_GlobalTheory_AutMult_Model_right_regular_constant_one
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_bf.hex_1b.Thm_Formalism_L2_Theta_isAutFunSm_const
import Theorems.hex_ca.hex_a4.Thm_GlobalTheory_Cusp_Model_constant_one_cuspidal_iff_anisotropic
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory NumberField Filter GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.Cusp
open GlobalTheory.Mem.Th GlobalTheory.Cusp.Model GlobalTheory.CuspDecay.Model
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.AutMult GlobalTheory.AutMult.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {χ : GA D V →* Circle}
namespace GlobalTheory.AutMult.Model
theorem _root_.solution (θ : InfF D) (A : CptF V) (h : wittIndex V = 0) : constEmb θ A ∈ formHom V θ A μ (charRep 1) := by
  refine ⟨fun x => ⟨⟨isAutFunSm_const θ V _, .of_invariant fun _ _ _ => rfl⟩, continuous_const, fun _ _ _ => rfl,
    fun r C hC => absurd hC (wittIndex_eq_zero_iff_isAniso.1 h r C)⟩,
    ContinuousLinearMap.toSpanSingleton ℂ (constantOneDividedPowerChartLift V μ), ⟨fun c => Submodule.smul_mem _ c ((constant_one_cuspidal_iff_anisotropic μ).2 h),
      fun g c => ?_⟩, fun x => ?_⟩
  · change ((1 : ℂ) * c) • constantOneDividedPowerChartLift V μ = RG V μ g (c • constantOneDividedPowerChartLift V μ)
    rw [map_smul, one_mul, right_regular_constant_one]
  · exact (lift_smul_ae (x : ℂ) (memL2_const 1).lift_toL2_ae_eq).trans (.of_forall fun _ => mul_one _)
end GlobalTheory.AutMult.Model
