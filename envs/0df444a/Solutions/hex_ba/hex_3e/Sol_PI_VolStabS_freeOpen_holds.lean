-- Prove2me | solution 1 for PI.VolStabS.freeOpen_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:46:16.239509+00:00
-- url     : https://prove2.me/submissions/4602009e-7930-4c57-8c02-e3675cd40b1d

import Mathlib
import Definitions.hex_56.hex_c9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibTop
import Definitions.hex_3f.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TensAll
import Definitions.hex_2b.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FreeOpen
import Theorems.hex_95.hex_1d.Thm_PI_VolStabS_TensAllW_isOpen_linIndep
import Theorems.hex_7c.hex_80.Thm_PI_VolStabS_TensAllW_lip_field
import Theorems.hex_4d.hex_36.Thm_PI_VolStabS_isOpen_units_Ainf
import Theorems.hex_37.hex_50.Thm_PI_VolStabS_isOpen_units_Fv
import Theorems.hex_f8.hex_b7.Thm_PI_VolStabS_lip_ainf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.AdicCompletionValuation
  PI.VolFromSW TensAllW
namespace PI.VolStabS
theorem _root_.solution : FreeOpen := by
  intro F E _ _ _ _ _ σ hCM M J hJ _ _ a _ _ X0 hT hdet
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hCM.2.2.1]; norm_num)
  refine ⟨isOpen_linIndep (Module.finBasis F E) (Ainf F) (isOpen_units_Ainf F) (lip_ainf F),
    fun v => ?_⟩
  exact isOpen_linIndep (Module.finBasis F E) (Fv F v) (isOpen_units_Fv F v) (lip_field _)
end PI.VolStabS
