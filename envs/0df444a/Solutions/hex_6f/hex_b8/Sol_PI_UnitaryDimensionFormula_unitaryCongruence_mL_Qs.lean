-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.unitaryCongruence.mL_Qs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:01:24.170144+00:00
-- url     : https://prove2.me/submissions/4dd7abf3-62f9-4c79-a44b-9aaed72bdfbe

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Theorems.hex_25.hex_71.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hA_int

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
namespace PI.UnitaryDimensionFormula.unitaryCongruence
theorem _root_.solution {f : VA I} (hf : f ∈ I.Lf) : mL I g ≤ Qs I g f := by
  unfold Formalism.L2.SG.HidaSetting.mL
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  show ZMod' I g (hA I f ((g : I.E ⊗[I.F] Af I.F) • x))
  rw [hA_smul_right]
  unfold Formalism.L2.SG.HidaSetting.ZMod'
  exact ⟨_, hA_int I hf hx, rfl⟩
end PI.UnitaryDimensionFormula.unitaryCongruence
