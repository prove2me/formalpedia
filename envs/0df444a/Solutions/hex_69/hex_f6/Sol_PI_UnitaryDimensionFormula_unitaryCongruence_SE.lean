-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.unitaryCongruence.SE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:31:55.524266+00:00
-- url     : https://prove2.me/submissions/70dde9a5-a59e-4ec5-a15b-4d15e38d1d5e

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Theorems.hex_d9.hex_1a.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_Mo_mono
import Theorems.hex_d7.hex_a3.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_sub_Mo
import Theorems.hex_f8.hex_d6.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_mL_Mo
import Theorems.hex_35.hex_06.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_pres
import Theorems.hex_90.hex_7d.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_lt_sub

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
variable (I : AutInst) (g : ℕ) {r k : ℕ} (e0 : Fin r → VA I) (z0 : VA I) (bw : Fin k → VA I)
namespace PI.UnitaryDimensionFormula.unitaryCongruence
theorem _root_.solution {x : I.Gf} (hx : x ∈ I.Kset)
    (hc : ∀ a : Fin r, (I.fmat x - 1) *ᵥ e0 a ∈ Mo I g (e0 '' {b | b.1 < a.1})) (m : ℕ) :
    ∀ v ∈ Mo I g (e0 '' {b | b.1 < m}), I.fmat x *ᵥ v ∈ Mo I g (e0 '' {b | b.1 < m}) := by
  refine pres I hx g _ _ (sub_Mo I) ?_ (mL_Mo I)
  rintro _ ⟨b, hb, rfl⟩
  exact Mo_mono I ((Set.image_mono (lt_sub (le_of_lt hb)) : e0 '' _ ⊆ e0 '' _)) (hc b)
end PI.UnitaryDimensionFormula.unitaryCongruence
