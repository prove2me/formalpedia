-- Prove2me | solution 1 for GlobalTheory.GLq.HcClass.hcT_isClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:02:09.429185+00:00
-- url     : https://prove2.me/submissions/d309b988-fce8-4df5-98e3-2d39fe84592c

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_8d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionRestrictionIsClassFunction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial GlobalTheory.GLm.ParBasic
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.HcClass
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.HcClass
theorem _root_.solution (a b n : ℕ) (Φ : Gn g a → Gn g b → ℂ) : IsClass (hcT a b Φ n) := by
  intro x w
  unfold hcT
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft w⁻¹) _ _ fun y => ?_
  rw [Equiv.coe_mulLeft, show (w⁻¹ * y)⁻¹ * x * (w⁻¹ * y) = y⁻¹ * (w * x * w⁻¹) * y by group]
end GlobalTheory.GLq.HcClass
