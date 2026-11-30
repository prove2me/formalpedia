-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.uwG_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:07:40.398498+00:00
-- url     : https://prove2.me/submissions/0cdb7e38-ec33-4d9b-9543-1f7dba9a9bf5

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_76.hex_51.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_orderedCechToCatCochainsOne_apply_valueAtSubset
import Theorems.hex_90.hex_c3.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_vLet_00
import Theorems.hex_3b.hex_af.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_vLet_01
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
open Formalism.FourierDecayAlt.Q
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
theorem _root_.solution (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (F : B.Mat k r → E) (hj : 0 ≤ r) :
    ∀ (w : List C.Letter) (a : Wd.Ix (Fin w.length)), uwG k r z z' F 0 hj w a = if a = Wd.e1 then F else 0
  | [], a => by
    rw [if_pos (funext fun i => i.elim0)]
    rfl
  | l :: w, a => by
    have IH := solution k r z z' F hj w (fun i => a i.succ)
    show vLet k r z z' 0 hj l (a 0) (uwG k r z z' F 0 hj w fun i => a i.succ) = _
    rcases Fin.exists_fin_two.1 ⟨a 0, rfl⟩ with h0 | h0
    · rw [h0, vLet_00, IH]
      have hiff : ((fun i : Fin w.length => a i.succ) = Wd.e1) ↔ a = Wd.e1 := by
        constructor
        · intro h
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · exact h0
          · exact congrFun h j
        · intro h
          funext i
          rw [h]
          rfl
      by_cases ha : a = Wd.e1
      · rw [if_pos (hiff.2 ha), if_pos ha]
      · rw [if_neg (fun h => ha (hiff.1 h)), if_neg ha]
    · rw [h0, vLet_01, if_neg]
      intro ha
      rw [ha, orderedCechToCatCochainsOne_apply_valueAtSubset] at h0
      exact absurd h0 (by decide)
end Formalism.FourierDecayAlt.P.Dx1.LZ
