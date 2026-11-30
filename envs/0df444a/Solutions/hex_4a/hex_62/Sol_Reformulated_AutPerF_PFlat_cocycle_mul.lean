-- Prove2me | solution 1 for Reformulated.AutPerF.PFlat.cocycle_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:30:14.763971+00:00
-- url     : https://prove2.me/submissions/38934be0-12c5-48a6-8902-ed0a59cb5217

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Theorems.hex_13.hex_1f.Thm_Reformulated_AutPerF_tateModule_map_eq_padicPow
import Theorems.hex_75.hex_ee.Thm_Reformulated_AutPerF_PFlat_map_eq_twist
import Theorems.hex_c2.hex_49.Thm_Reformulated_AutPerF_PFlat_cocycle_eq_iff
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_97.hex_cf.Thm_Reformulated_AutPerF_PFlat_twist_twist
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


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
namespace PFlat
theorem _root_.solution (ϖ : PFlat p R) (e e' : R ≃+* R) :
    ϖ.cocycle (e * e') = ϖ.cocycle e + cyclotomicCharacter R p e * ϖ.cocycle e' := by
  have h : ((e * e' : R ≃+* R) : R →+* R) = (e : R →+* R).comp (e' : R →+* R) := rfl
  rw [PFlat.cocycle_eq_iff, h, ← PFlat.map_map, ϖ.map_eq_twist e', PFlat.map_twist,
    ϖ.map_eq_twist e, PFlat.twist_twist, tateModule.map_eq_padicPow, ← padicPow_mul,
    ← padicPow_add, add_comm, mul_comm]
end PFlat
end Reformulated.AutPerF
