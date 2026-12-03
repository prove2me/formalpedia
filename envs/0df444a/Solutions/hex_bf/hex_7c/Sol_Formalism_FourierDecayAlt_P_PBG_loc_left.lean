-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.loc_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:51:22.396319+00:00
-- url     : https://prove2.me/submissions/55b806ab-310a-4cec-b4d2-1e61b6fb9b31

import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseIndexConstantInjective
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_6e.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_LyQminorLeft
import Definitions.hex_48.hex_ef.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GroupFactorizationHolds
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_6d.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothLevOfLoc
import Theorems.hex_1f.hex_d5.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gv_mul
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {K : B.Mat k r → E}
    {s x : B.Mat k r} (hs : s ∈ B.GV k r) (h : CapelliWordSumExpansion.Loc (⊤ : ℕ∞) K (s * x)) :
    CapelliWordSumExpansion.Loc (⊤ : ℕ∞) (fun y => K (s * y)) x := by
  obtain ⟨U, f', hU, hsxU, hf', he⟩ := h
  have hc : Continuous (fun y : B.Mat k r => s * y) := continuous_const.mul continuous_id
  refine ⟨(fun y => s * y) ⁻¹' U, fun y => f' (s * y), hU.preimage hc, hsxU, ?_, fun y hy hyG => ?_⟩
  · let L : B.Mat k r →ₗ[ℝ] B.Mat k r :=
      { toFun := fun y => s * y, map_add' := fun a b => Matrix.mul_add s a b,
        map_smul' := fun c y => Matrix.mul_smul s c y }
    have hl : ContDiff ℝ (⊤ : ℕ∞) (fun y : B.Mat k r => s * y) := (LinearMap.toContinuousLinearMap L).contDiff
    exact hf'.comp hl.contDiffOn (fun y hy => hy)
  · exact he _ hy (Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_mul hs hyG)
end Formalism.FourierDecayAlt.P.PBG
