-- Prove2me | solution 1 for PI.VolSemiDirect.W.projStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:11:47.673823+00:00
-- url     : https://prove2.me/submissions/e685b75e-135a-4d69-b013-3ae5b62b1dbc

import Mathlib
import Definitions.hex_10.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjHA
import Definitions.hex_de.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_SemiDefs
import Definitions.hex_f0.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjStep
import Theorems.hex_05.hex_cd.Thm_PI_VolSemiDirect_W_sigma_invol
import Theorems.hex_9a.hex_b0.Thm_PI_VolSemiDirect_W_piHom_H
import Theorems.hex_87.hex_cb.Thm_PI_VolSemiDirect_W_piHom_N
import Theorems.hex_ae.hex_c1.Thm_PI_VolSemiDirect_W_piHom_S

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField
open scoped TensorProduct
namespace PI.VolSemiDirect.W
theorem _root_.solution (hC : PiCont) (hR : PiRat) : ProjStep := by
  intro F E _ _ _ _ _ σ hCM M J hJ r P T hr hP
  have hσσ := sigma_invol hCM
  refine ⟨piHom hσσ hJ hP, ?_, fun s hs => piHom_H hσσ hJ hP s hs,
    fun s hs => piHom_N hσσ hJ hP s hs, fun s => piHom_S hσσ hJ hP s,
    fun s hs => hR F E σ M J r P T hσσ hJ hP s s.2 hs⟩
  exact (hC F E σ M J r P T hσσ hJ hP).subtype_mk _
end PI.VolSemiDirect.W
