-- Prove2me | solution 1 for GlobalTheory.MomOne.isWtOn_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:12:03.174566+00:00
-- url     : https://prove2.me/submissions/a53a28e8-dd10-4e00-9f44-a0035bbef61c

import Mathlib
import Definitions.hex_d6.hex_7b.Def_Formalism_PeriodIntegrals_IsLowUnitH
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CayleyExistsAndAny
import Definitions.hex_19.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralLeOfHighest

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.MomOne
open PI.UpqRep
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {τ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.MomOne
theorem _root_.solution {Λ : Fin n → ℝ} {v : H} (hv : IsWtOn (Kset ε) τ Λ v) (a : ℂ) :
    IsWtOn (Kset ε) τ Λ (a • v) := by
  intro θ hθ
  rw [map_smul, hv θ hθ, smul_comm]
end GlobalTheory.MomOne
