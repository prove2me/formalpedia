-- Prove2me | solution 1 for Formalism.L2.Th1.Top.kappa_integral_of_calculation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:07:00.504823+00:00
-- url     : https://prove2.me/submissions/b3ac9b84-0e49-494a-a4f0-40fb4cd79ba5

import Definitions.hex_63.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_UniformGaussModelCondition
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_d3.hex_7e.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Joints
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds
import Definitions.hex_0a.hex_2d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ComplexMultiplicationFieldData
import Definitions.hex_91.hex_e7.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_KappaIntegralOfCalculation
import Theorems.hex_56.hex_04.Thm_Formalism_L2_Th1_D_frobSq
import Theorems.hex_e9.hex_78.Thm_Formalism_L2_Th1_E_generalIntOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq cob UnrOK IsLawOfLog)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.G (unitBall)
namespace Formalism.L2.Th1.Top
theorem _root_.solution (hC : CalcC) : uniformGaussModelConditionReformulated := by
  intro l _ hl g2 g3 ε s2 hg2 hg3 hε hθ σ hU F hF hN n _ _ Θ γ hγ hK
  obtain ⟨hFr, hF1, hall, hbin⟩ := hC l hl g2 g3 ε s2 hg2 hg3 hε hθ σ hU F hF hN
  have hσ : ∀ a : MaximalUnramifiedExtension l, ‖a‖ ≤ 1 → ‖σ a‖ ≤ 1 := (frobSq (MaximalUnramifiedExtension l) l σ hU).2
  let _ : StarRing (BrC.Osub σ) := BrC.starO hσ
  have hun : (Matrix.of fun a b => (⟨γ a b, BrC.mem_Osub.2 (hγ.1 a b)⟩ : BrC.Osub σ)).conjTranspose *
      (Matrix.of fun a b => (⟨γ a b, BrC.mem_Osub.2 (hγ.1 a b)⟩ : BrC.Osub σ)) = 1 := by
    ext a b
    rw [Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum, Matrix.one_apply]
    have h := hγ.2 a b
    have e : ((if a = b then (1 : BrC.Osub σ) else 0 : BrC.Osub σ) : MaximalUnramifiedExtension l) =
        if a = b then 1 else 0 := by split_ifs <;> rfl
    rw [e, ← h]
    rfl
  exact Formalism.L2.Th1.E.generalIntOf ℂ_[l] (unitBall ℂ_[l]) (fun _ => Iff.rfl)
    (lgF ℂ_[l] l) (expF ℂ_[l] l) (PowerSeries.map (MaximalUnramifiedExtension l).subtype (phFF l g2 g3 s2 ε)) hFr
    (BrC.Osub σ) ((MaximalUnramifiedExtension l).subtype.comp (BrC.Osub σ).subtype)
    (fun α => (hall α.1 α.2.1 α.2.2).1)
    (fun z hz => hbin z.1 z.2.1 (congrArg Subtype.val hz))
    hF1
    (fun α => (hall α.1 α.2.1 α.2.2).2.1)
    (fun α => (hall α.1 α.2.1 α.2.2).2.2)
    n Θ (Matrix.of fun a b => (⟨γ a b, BrC.mem_Osub.2 (hγ.1 a b)⟩ : BrC.Osub σ)) hun hK
end Formalism.L2.Th1.Top
