-- Prove2me | solution 2 for GlobalTheory.T.degreeRootDiscrBound_kummerFieldOfPowerIdealRoots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:22:54.146942+00:00
-- url     : https://prove2.me/submissions/60a8bce9-9033-4e71-9615-5ea0c0e4b12f

import Mathlib
import Definitions.hex_11.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegreeRootDiscrBoundKummerFieldOfPowerIdealRoots
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_ab.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegreeRootDiscrBoundKummerFieldOfPowerIdealRootsStatement
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_17.hex_a6.Thm_GlobalTheory_FieldSize_sz_kummerField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.FieldSize
open scoped IntermediateField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (φ : E →+* ℂ) (h : ℕ), 0 < h → Sz (kummerField φ h) (Real.log (Module.finrank ℚ E) + ((NumberField.Units.rank E + 2) * Real.log h + Real.log (classNumber E))) (Real.log |((discr E : ℤ) : ℝ)| / Module.finrank ℚ E + ((NumberField.Units.rank E + 2) * Real.log h + Real.log (classNumber E))) := by
  first | exact @GlobalTheory.FieldSize.sz_kummerField | exact GlobalTheory.FieldSize.sz_kummerField | (intros; apply GlobalTheory.FieldSize.sz_kummerField <;> assumption)
end _root_.GlobalTheory.T
