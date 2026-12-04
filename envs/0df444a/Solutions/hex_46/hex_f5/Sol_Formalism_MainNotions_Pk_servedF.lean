-- Prove2me | solution 1 for Formalism.MainNotions.Pk.servedF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:32:40.960001+00:00
-- url     : https://prove2.me/submissions/eb59b99b-e3b6-430c-a29b-7ec794671f4a

import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
import Definitions.hex_52.hex_21.Def_Formalism_SharpRestriction_SmoothDesignExistence_LatticeIndexTer
import Definitions.hex_46.hex_f5.Def_Formalism_SharpRestriction_SmoothDesignExistence_WithSmOfWithCh
import Definitions.hex_ad.hex_68.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLw
import Definitions.hex_a7.hex_74.Def_Formalism_SharpRestriction_SmoothDesignExistence_FamilyLevelPrimeInputsOfSizes
import Theorems.hex_7f.hex_42.Thm_Formalism_MainNotions_Pk_servedModel_of_params
import Theorems.hex_a9.hex_58.Thm_Formalism_BasicNotions_Scale_ez_pos
import Theorems.hex_ac.hex_92.Thm_Formalism_MainNotions_FamCore_L_ez


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable {eps : ℝ} (Fm : FamP eps)
variable {Fm}
namespace Formalism.MainNotions.Pk
theorem _root_.solution (he : 0 < eps) : DIV.Ev Fm fun x _ i => WeightDegreeSizes.ServedHasModel (Fm.Gx x i) Fm.GK :=
  ⟨(3 : ℝ) ^ (5 / Fm.ez), fun x h3 h1 i => servedModel_of_params (Fm.params x h1 i) _ _ (by
    have hez : 0 < Fm.ez := by rw [← Fm.L_ez x i]; exact (Fm.L x i).sc.ez_pos
    rw [Fm.L_x x i h1, Fm.L_ez x i]
    calc (3 : ℝ) = ((3 : ℝ) ^ (5 / Fm.ez)) ^ (Fm.ez / 5) := by
          rw [← Real.rpow_mul (by norm_num), show 5 / Fm.ez * (Fm.ez / 5) = 1 by field_simp, Real.rpow_one]
      _ ≤ x ^ (Fm.ez / 5) := Real.rpow_le_rpow (by positivity) h3 (by positivity))⟩
end Formalism.MainNotions.Pk
