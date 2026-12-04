-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.unitaryCongruence.cong_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:13:27.43422+00:00
-- url     : https://prove2.me/submissions/0dfdac1a-ffbd-4315-826e-4af26f667430

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Theorems.hex_b2.hex_fa.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_K_inv
import Theorems.hex_43.hex_d1.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_inv_id
import Theorems.hex_fb.hex_05.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_SR
import Theorems.hex_81.hex_bc.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_inv_e
import Theorems.hex_9f.hex_ec.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_inv_b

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
theorem _root_.solution {x : I.Gf} (hx : x ∈ I.Kset) (hcx : K2cong I g e0 z0 bw x) :
    K2cong I g e0 z0 bw x⁻¹ := by
  unfold Formalism.L2.SG.HidaSetting.K2cong at hcx ⊢
  obtain ⟨hx1, hx2, hx3⟩ := hcx
  refine ⟨inv_e I g e0 hx hx1, ?_, inv_b I g e0 bw hx hx1 hx3⟩
  show (I.fmat x⁻¹ - 1) *ᵥ z0 ∈ Mo I g (Set.range e0)
  rw [inv_id I]
  exact neg_mem (SR I g e0 (K_inv I hx) (inv_e I g e0 hx hx1) _ hx2)
end PI.UnitaryDimensionFormula.unitaryCongruence
