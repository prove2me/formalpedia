-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_IsQuadraticCharacterOf_sq_eq_one_86aeadb5c0f4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:56:16.536451+00:00
-- url     : https://prove2.me/submissions/95341927-6483-4819-8a75-06a6c333f79f

import Mathlib
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Definitions.hex_f7.hex_25.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_UnitLevels_KrFieldExample
import Definitions.hex_df.hex_67.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_UnitLevels_KrCharsStatements
import Theorems.hex_50.hex_52.Thm_GroundTheory_Global_ideleClassNorm_ideleClassMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open NumberField NumberField.InfinitePlace IsDedekindDomain ComplexConjugate
open GroundTheory.Global GroundTheory.Global.AdeleBaseChange
open scoped NumberField.AdeleRing nonZeroDivisors
variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GroundTheory.Heights₂.Theta
namespace IsQuadraticCharacterOf
theorem _root_.solution {η : HeckeCharacter F} (h : IsQuadraticCharacterOf E η)
    (h2 : Module.finrank F E = 2) (x : IdeleClassGroup F) : η x ^ 2 = 1 := by
  rw [← map_pow, h, ← h2, ← ideleClassNorm_ideleClassMap]
  exact ⟨_, rfl⟩
end IsQuadraticCharacterOf
end GroundTheory.Heights₂.Theta
