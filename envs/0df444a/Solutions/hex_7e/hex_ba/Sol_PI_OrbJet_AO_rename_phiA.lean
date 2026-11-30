-- Prove2me | solution 1 for PI.OrbJet.AO.rename_phiA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:19:59.540934+00:00
-- url     : https://prove2.me/submissions/7a4191bb-3843-4116-a063-6b669e8487b5

import Definitions.hex_76.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_LogInv
import Definitions.hex_6f.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_ProdMonomialOne
import Theorems.hex_2a.hex_cd.Thm_PI_OrbJet_AO_rename_psubst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.OrbJet PI.OrbJet.AO
open MvPowerSeries
variable {p : ℕ} [Fact p.Prime]
variable {σ τ υ : Type*}
namespace PI.OrbJet.AO
theorem _root_.solution [Finite σ] [Finite τ] (e : σ ↪ τ) (c : ℂ_[p]) (w : σ) :
    rename e (phiA p c w) = phiA p c (e w) := by
  rw [phiA, phiA, map_mul, rename_C, rename_psubst e (PowerSeries.HasSubst.X w), rename_X]
end PI.OrbJet.AO
