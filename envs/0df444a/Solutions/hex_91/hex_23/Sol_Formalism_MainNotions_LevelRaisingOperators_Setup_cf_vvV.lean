-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.Setup.cf_vvV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:08:16.894171+00:00
-- url     : https://prove2.me/submissions/625abaa9-b385-462d-803a-9e5ae9c3f6c4

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Theorems.hex_09.hex_11.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_add
import Theorems.hex_75.hex_07.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_zero
import Theorems.hex_f5.hex_1e.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_add
import Theorems.hex_fb.hex_a8.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_zero
import Theorems.hex_62.hex_08.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_one
import Theorems.hex_9b.hex_d0.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_cf_TmatV
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
open Filter
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LevelRaisingOperators
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WirtingerDerivatives Formalism.MainNotions.S.LevR
open Formalism.MainNotions.LevelRaisingOperators.Setup
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Setup r E)
  {f : (Fin (r + 1) → ℂ) → ℂ}
namespace Formalism.MainNotions.LevelRaisingOperators.Setup
theorem _root_.solution (hf : S.HO f) (Y : ℂ) : ∀ (i : ℕ) (h : i ≤ r) (a : Fin 2), CommF S.U f (vvV (E := E) Y i h a)
  | 0, _, a => by
    fin_cases a
    · exact CommF.one
    · exact CommF.zero
  | i + 1, h, a => by
    have h0 := solution hf Y i (by omega)
    have e : vvV (E := E) Y (i + 1) h a =
        TmatV (⟨i, by omega⟩ : Fin (r + 1)) Y a 0 ∘ vvV Y i (by omega) 0 +
        TmatV (⟨i, by omega⟩ : Fin (r + 1)) Y a 1 ∘ vvV Y i (by omega) 1 := by
      rw [vvV, vecT, Fin.sum_univ_two]
    rw [e]
    exact ((S.cf_TmatV hf _ Y a 0).comp (h0 0)).add ((S.cf_TmatV hf _ Y a 1).comp (h0 1))
end Formalism.MainNotions.LevelRaisingOperators.Setup
