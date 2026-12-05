-- Prove2me | solution 1 for GlobalTheory.T.criticalLevel_le_pow_allPlaces
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:30:37.644716+00:00
-- url     : https://prove2.me/submissions/60cb6736-25a3-4d32-bda1-294f4c173cb4

import Mathlib
import Definitions.hex_25.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CriticalLevelLePowAllPlaces
import Definitions.hex_44.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypFam
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_4e.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CriticalLevelLePowAllPlacesStatement
import Theorems.hex_be.hex_f6.Thm_GlobalTheory_CritLevelUpper_tcrit_le_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
set_option maxHeartbeats 1000000
theorem solution : Formalism.L2.SG.Pf.SzHypFD.DsigHC → ∀ (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 : ℝ), Ties D → Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 → 40 ≤ Cl → ∀ u τ, Tcrit D u τ ≤ large₂.sc.b ^ ((4 * Cg + 12) * (D.R.m : ℝ)) := by
  first | exact @GlobalTheory.CritLevelUpper.tcrit_le_pow | exact GlobalTheory.CritLevelUpper.tcrit_le_pow | (intros; apply GlobalTheory.CritLevelUpper.tcrit_le_pow <;> assumption)
