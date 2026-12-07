-- Prove2me | solution 1 for CrystallineSemistableComparison.range_le_bcr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:42:38.211487+00:00
-- url     : https://prove2.me/submissions/55cbf9bf-bb89-4d3e-bcc5-b4fbe2336458

import Mathlib
import Definitions.hex_a8.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BcrisRegularPeriodRing
import Definitions.hex_47.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_Imports
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_92.hex_3d.Def_GroundTheory_PAdicHodge_BCrisEigenMaps
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
import Definitions.hex_f5.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_CrBase
import Theorems.hex_f6.hex_a6.Thm_CrystallineSemistableComparison_eq_mul_inv_pow
import Theorems.hex_b7.hex_4c.Thm_CrystallineSemistableComparison_l_ne
import Theorems.hex_53.hex_d2.Thm_CrystallineSemistableComparison_iC_mem_bcr
import Theorems.hex_8e.hex_08.Thm_CrystallineSemistableComparison_linv_mem_bcr
import Theorems.hex_8d.hex_ec.Thm_CrystallineSemistableComparison_tinv_mem_bcr
import Theorems.hex_33.hex_8a.Thm_DeRhamTwist_Twist_tQ_ne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_FrobInj_pow_mem
import Theorems.hex_c0.hex_80.Thm_GlobalTheory_MemLoc_KerAll_l_ne
import Theorems.hex_0a.hex_3c.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap
import Theorems.hex_0d.hex_91.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_algebraMap
import Theorems.hex_85.hex_b4.Thm_GroundTheory_PAdicHodge_exists_mul_eq_of_away_away
import Theorems.hex_87.hex_9b.Thm_GroundTheory_PAdicHodge_untilt_frobeniusEquiv_symm_epsilon_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
local notation "ιB" => ACris.iotaB (untilt_epsilon (p := l)) untilt_frobeniusEquiv_symm_epsilon_ne_one
set_option maxHeartbeats 1600000
namespace CrystallineSemistableComparison
theorem _root_.solution : (ιB).range ≤ Bcr l := by
  rintro _ ⟨u, rfl⟩
  obtain ⟨w, n, m, h⟩ := exists_mul_eq_of_away_away (ACris.iota ℂ_[l] l) (ACris.iotaPlus ℂ_[l] l)
    (fun a => ACris.iotaPlus_algebraMap a) (algebraMap (BdRp l) (BdR l)) ιB
    (fun x => ACris.iotaB_algebraMap _ _ x) u
  have e1 : algebraMap (BdRp l) (BdR l) (ACris.iotaPlus ℂ_[l] l
      (algebraMap (ACris.ACris ℂ_[l] l) (ACris.BCrisPlus ℂ_[l] l) (ACris.periodT (untilt_epsilon (p := l)))) ^ n *
      ACris.iota ℂ_[l] l (l : ACris.ACris ℂ_[l] l) ^ m) = tQ l ^ n * (l : BdR l) ^ m := by
    rw [ACris.iotaPlus_algebraMap, map_mul, map_pow, map_pow, map_natCast, map_natCast]
    rfl
  rw [e1] at h
  rw [eq_mul_inv_pow DeRhamTwist.Twist.tQ_ne l_ne h]
  exact mul_mem (mul_mem (iC_mem_bcr w) (pow_mem tinv_mem_bcr _)) (pow_mem linv_mem_bcr _)
end CrystallineSemistableComparison
