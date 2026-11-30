-- Prove2me | solution 1 for MassDataLevelSSteps.LatW.crd_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:14:08.112505+00:00
-- url     : https://prove2.me/submissions/8c1ffad8-957e-4df4-9c97-cf003c8466e6

import Mathlib
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_2a.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatAdapted
import Theorems.hex_f6.hex_be.Thm_MassDataLevelSSteps_LatW_crd_add
import Theorems.hex_92.hex_b7.Thm_MassDataLevelSSteps_LatW_crd_zero
import Theorems.hex_38.hex_1c.Thm_MassDataLevelSSteps_LatW_crd_smul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps MassDataLevelSSteps.LatW
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace MassDataLevelSSteps.LatW
theorem _root_.solution {S : Set (VS D).V} {y : (VS D).V} (hy : y ∈ Submodule.span D.host.E S) :
    crd X y ∈ Submodule.span X.B.I.E (crd X '' S) := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [crd_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [crd_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [crd_smul]; exact Submodule.smul_mem _ _ hx
end MassDataLevelSSteps.LatW
