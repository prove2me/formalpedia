-- Prove2me | solution 1 for Reformulated.AutPerF.Bcris.map_t
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:33:20.354323+00:00
-- url     : https://prove2.me/submissions/36857ece-e026-4dc2-9623-df5af878fd8e

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Theorems.hex_fa.hex_6d.Thm_Reformulated_AutPerF_Bcris_t_eq_logTeich
import Theorems.hex_13.hex_1f.Thm_Reformulated_AutPerF_tateModule_map_eq_padicPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open Reformulated Reformulated.AutPerF
universe u v
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
open tateModule
variable [IsDomain R] [ValuationRing R] [IsAlgClosed (FractionRing R)] [CharZero R]
variable (p R)
variable {p R}
namespace Reformulated.AutPerF
namespace Bcris
theorem _root_.solution (e : R ≃+* R) (he : Function.Injective (e : R →+* R)) :
    Bcris.map p (e : R →+* R) he (Bcris.t p R) =
      ((cyclotomicCharacter R p e : ℤ_[p]) : ℚ_[p]) • Bcris.t p R := by
  rw [Bcris.t_eq_logTeich, Bcris.map_logTeich, tateModule.map_eq_padicPow,
    Bcris.logTeich_padicPow, Algebra.smul_def]
end Bcris
end Reformulated.AutPerF
