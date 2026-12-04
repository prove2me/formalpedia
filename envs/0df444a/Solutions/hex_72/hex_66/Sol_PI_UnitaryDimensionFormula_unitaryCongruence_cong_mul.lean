-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.unitaryCongruence.cong_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:44:52.527297+00:00
-- url     : https://prove2.me/submissions/97956950-87d0-4332-aa9b-8686905d4c41

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Theorems.hex_cc.hex_d7.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_mul_id
import Theorems.hex_69.hex_f6.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_SE
import Theorems.hex_fb.hex_05.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_SR
import Theorems.hex_b9.hex_f8.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_SB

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
theorem _root_.solution {x y : I.Gf} (hx : x ∈ I.Kset) (hcx : K2cong I g e0 z0 bw x)
    (hcy : K2cong I g e0 z0 bw y) : K2cong I g e0 z0 bw (x * y) := by
  unfold Formalism.L2.SG.HidaSetting.K2cong at hcx hcy ⊢
  obtain ⟨hx1, hx2, hx3⟩ := hcx
  obtain ⟨hy1, hy2, hy3⟩ := hcy
  refine ⟨fun a => ?_, ?_, fun i => ?_⟩
  · show (I.fmat (x * y) - 1) *ᵥ e0 a ∈ Mo I g (e0 '' {b | b.1 < a.1})
    rw [mul_id I]
    exact add_mem (SE I g e0 hx hx1 a.1 _ (hy1 a)) (hx1 a)
  · show (I.fmat (x * y) - 1) *ᵥ z0 ∈ Mo I g (Set.range e0)
    rw [mul_id I]
    exact add_mem (SR I g e0 hx hx1 _ hy2) hx2
  · show (I.fmat (x * y) - 1) *ᵥ bw i ∈ Mo I g (Set.range e0 ∪ bw '' {j | j.1 < i.1})
    rw [mul_id I]
    exact add_mem (SB I g e0 bw hx hx1 hx3 i.1 _ (hy3 i)) (hx3 i)
end PI.UnitaryDimensionFormula.unitaryCongruence
