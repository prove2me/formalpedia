-- Prove2me | solution 2 for GlobalTheory.Mem.hcStdU_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:35:58.75288+00:00
-- url     : https://prove2.me/submissions/4e0ad99b-4d39-4424-8968-2fedd63e1155

import Mathlib
import Definitions.hex_35.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DuStarPos
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_1f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HarishChandraParameterFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open GlobalTheory GlobalTheory.Mem
theorem solution (k Del : ℕ) (uF uL : ℤ) (c : Fin (k - 2) → Bool) :
    hcStdU k Del uF uL c 0 = (uF : ℚ) + 1 / 2 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
