-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.db_pi_le_v
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:01:18.524788+00:00
-- url     : https://prove2.me/submissions/aae5f8d2-a9db-49a9-a09b-ad5930a57237

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_24.hex_e2.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_rdE
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JDB
open Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.GlobalTheoryTheory.JDB
theorem _root_.solution (D : D7) : Real.pi ≤ D.host.v := by
  have he : (2 : ℝ) ≤ (D.R.e : ℝ) := by exact_mod_cast D.host.two_le_e
  have h1 : (2 : ℝ) ^ (-(D.R.e : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  have h2 : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ ((D.R.e : ℝ) + 1 - (2 : ℝ) ^ (-(D.R.e : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have h2' : (4 : ℝ) ≤ (2 : ℝ) ^ ((D.R.e : ℝ) + 1 - (2 : ℝ) ^ (-(D.R.e : ℝ))) := by
    have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    linarith
  have hd : (7 : ℝ) ≤ D.host.d := by
    have := D.host.hyp.2.2.2.1
    exact_mod_cast (by omega : 7 ≤ D.host.d)
  have h3 : (2 : ℝ) ≤ Real.sqrt (D.host.d : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have h4 : 8 ≤ D.host.rdE := by
    have := db_rdE D
    nlinarith
  unfold Host.v
  linarith [Real.pi_le_four]
end Formalism.MainNotions.GlobalTheoryTheory.JDB
