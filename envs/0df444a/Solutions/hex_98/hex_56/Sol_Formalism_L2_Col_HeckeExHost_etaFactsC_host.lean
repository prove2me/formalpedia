-- Prove2me | solution 1 for Formalism.L2.Col.HeckeExHost.etaFactsC_host
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:20:05.939495+00:00
-- url     : https://prove2.me/submissions/a1740db5-6bd3-45bb-a4c1-0cf803d11b9b

import Mathlib
import Definitions.hex_be.hex_c8.Def_Formalism_LocalToGlobal_Columns_HeckeEx
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_a3.hex_81.Def_Formalism_LocalToGlobal_Columns_HeckeExHost
import Theorems.hex_89.hex_9e.Thm_Formalism_L2_Col_HeckeExHost_unram_of
import Theorems.hex_b4.hex_fa.Thm_Formalism_L2_Col_HeckeExHost_fixF_of
import Theorems.hex_ce.hex_ab.Thm_Formalism_L2_Col_HeckeExHost_onePsi_of
import Theorems.hex_cb.hex_52.Thm_Formalism_L2_Col_HeckeExHost_dsplit_of
import Theorems.hex_ef.hex_38.Thm_Formalism_L2_Col_HeckeExHost_sqrtHO_coe
import Theorems.hex_c4.hex_c8.Thm_Formalism_L2_Col_HeckeExHost_sqrtH_star
import Theorems.hex_3e.hex_c5.Thm_Formalism_L2_Col_HeckeExHost_sqrtH_ne
import Theorems.hex_af.hex_37.Thm_Formalism_L2_Col_HeckeExHost_sqrtH_pos
import Theorems.hex_94.hex_79.Thm_Formalism_L2_Col_HeckeExHost_roots_host
import Theorems.hex_d1.hex_37.Thm_Formalism_L2_Col_HeckeExHost_move_host
import Theorems.hex_c5.hex_7b.Thm_Formalism_L2_Col_Fields_AbelianUnramifiedExtensionConditions_four_dvd_f
import Theorems.hex_6e.hex_bc.Thm_Formalism_L2_Col_base_fields_conditions
import Theorems.hex_f7.hex_6c.Thm_Formalism_L2_Col_hostFields_ok
import Theorems.hex_d0.hex_64.Thm_PI_HostPsiFactsWork_card4
import Theorems.hex_b5.hex_2e.Thm_PI_HostPsiFactsWork_onePsi
import Theorems.hex_f4.hex_31.Thm_PI_UnitaryGroupMassFormula_HostFieldFacts_roots
import Theorems.hex_65.hex_5e.Thm_PI_UnitaryGroupMassFormula_HostPrimeFacts_unram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.HeckeExHost
open Formalism.L2.Host Formalism.L2.Host.CharEx Formalism.L2.Col.HeckeEx Formalism.L2.DIV
open scoped Pointwise
variable {R : Formalism.BasicNotions.Ranks} (H : Formalism.BasicNotions.Host R) (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL]
  (hE : H.EQ ≤ LL)
namespace Formalism.L2.Col.HeckeExHost
theorem _root_.solution (hmu : H.toHostRaw.MuPM) :
    EtaFactsC (hostFields H.toHostRaw ι LL hE) (sig0 ι LL) (sqrtH H ι LL hE) where
  unram P _ := unram_of (base_fields_conditions H ι LL hE) P
  onePsi w := onePsi_of (hostFields_ok H ι LL hE) (sig0 ι LL) (sqrtH_ne H ι LL hE) (sqrtH_star H ι LL hE)
    (sqrtH_pos H ι LL hE) w
  fixF := fixF_of (hostFields_ok H ι LL hE) (sqrtH_ne H ι LL hE) (sqrtH_star H ι LL hE)
  roots := roots_host H ι LL hE hmu
  sqrt_ne := sqrtH_ne H ι LL hE
  isCMField_complexConj_s_eq_neg := sqrtH_star H ι LL hE
  sqrt_pos s hs i := by rw [hs]; exact sqrtH_pos H ι LL hE i
  card4 := (base_fields_conditions H ι LL hE).four_dvd_f
  dsplit := dsplit_of (hostFields_ok H ι LL hE) (sqrtHO H ι LL hE) (sqrtHO_coe H ι LL hE) (move_host H ι LL hE)
end Formalism.L2.Col.HeckeExHost
