-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.unitaryCongruence.psi_mul_of_Z
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:45:16.731411+00:00
-- url     : https://prove2.me/submissions/89f15fe3-d9b2-49e1-b600-e00576430ec3

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Theorems.hex_66.hex_1a.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_divN_add
import Theorems.hex_0c.hex_97.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_psi_Z

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst) (g : ℕ)
variable {ψ : I.E ⊗[I.F] Af I.F → ℂ} (hadd : ∀ x y, ψ (x + y) = ψ x * ψ y)
  (hint : ∀ x ∈ IntAf I.F I.E, ψ x = 1)
include hadd hint
namespace PI.UnitaryDimensionFormula.unitaryCongruence
theorem _root_.solution (hg : g ≠ 0) {a b c : I.E ⊗[I.F] Af I.F} (h : ZMod' I g (c - a - b)) :
    ψ (divN I g c) = ψ (divN I g a) * ψ (divN I g b) := by
  have e : c = (c - a - b) + a + b := by abel
  rw [e, divN_add I g, divN_add I g, hadd, hadd,
    psi_Z (I := I) (g := g) (hadd := hadd) (hint := hint) hg h, one_mul]
end PI.UnitaryDimensionFormula.unitaryCongruence
