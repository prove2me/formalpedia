-- Prove2me | solution 1 for GlobalTheory.T.exists_primitiveRoot_in_rayClassField_natModulus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:57:13.757424+00:00
-- url     : https://prove2.me/submissions/634372c5-34d4-4b05-b08e-84b2649e5459

import Mathlib
import Definitions.hex_eb.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimitiveRootInRayClassFieldNatModulus
import Definitions.hex_3c.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SmulCommClassGalIntegers
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_7e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimitiveRootInRayClassFieldNatModulusStatement
import Theorems.hex_2b.hex_0c.Thm_GlobalTheory_RayRootOfUnity_exists_isPrimitiveRoot_of_isRay


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H] [Algebra K H] [IsAbelianGalois K H] {n : ℕ}, n ≠ 0 → GlobalTheory.FieldSize.IsRay H (Ideal.span {(n : 𝓞 K)}) → ∃ ζ : H, IsPrimitiveRoot ζ n := by
  first | exact @GlobalTheory.RayRootOfUnity.exists_isPrimitiveRoot_of_isRay | exact GlobalTheory.RayRootOfUnity.exists_isPrimitiveRoot_of_isRay | (intros; apply GlobalTheory.RayRootOfUnity.exists_isPrimitiveRoot_of_isRay <;> assumption)
end _root_.GlobalTheory.T
