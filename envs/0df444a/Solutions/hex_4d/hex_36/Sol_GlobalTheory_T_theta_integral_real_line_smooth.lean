-- Prove2me | solution 1 for GlobalTheory.T.theta_integral_real_line_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T03:37:22.692481+00:00
-- url     : https://prove2.me/submissions/84f2523f-e794-4ace-a667-47490e41ec0c

import Mathlib
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralRealLineSmooth
import Definitions.hex_b3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombRSingleNil
import Definitions.hex_1e.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralRealLineSmoothStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_12.hex_f2.Thm_GlobalTheory_ThK_ZFinHasDer_hasDerivAt_I_derR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.FiniteLevelDerivatives
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hσ : ∀ x, σ (σ x) = x) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), GlobalTheory.ThK.KP → IsTriple B G X om om' →
    ∀ (c : E) (hc : c ≠ 0), σ c = -c → ∀ Φ ∈ GlobalTheory.ThK.PolData B G.M,
    ∀ γ : ℝ → GAd σ (c • G.W.J.map σ), IsRealLine σ (c • G.W.J.map σ) γ →
      ∀ h, HasDerivAt (fun t : ℝ => G.M.I om (om (1, back hσ G.W.J hc γ t) Φ) h) (G.M.I om (derR om (back hσ G.W.J hc γ) Φ) h) 0 := by
  first | exact @GlobalTheory.ThK.ZFinHasDer.hasDerivAt_I_derR | exact GlobalTheory.ThK.ZFinHasDer.hasDerivAt_I_derR | (intros; apply GlobalTheory.ThK.ZFinHasDer.hasDerivAt_I_derR <;> assumption)
end _root_.GlobalTheory.T
