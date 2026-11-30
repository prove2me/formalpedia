-- Prove2me | solution 1 for Formalism.L2.Th1.E.AnaSysW.wpBridge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:14:36.539835+00:00
-- url     : https://prove2.me/submissions/4d9f09ed-20a9-4f9c-ba81-10c9447913d4

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Theorems.hex_be.hex_f8.Thm_Formalism_L2_Th1_E_AnaSysW_lattice_model_map
import Theorems.hex_c1.hex_4f.Thm_Formalism_L2_Th1_E_AnaSysW_lattice_model_g2
import Theorems.hex_6c.hex_2b.Thm_Formalism_L2_Th1_E_AnaSysW_lattice_model_g3
import Theorems.hex_12.hex_6c.Thm_Formalism_L2_Th1_A_zMap
import Theorems.hex_eb.hex_60.Thm_Formalism_L2_Th1_F_curve_weierstrass_series_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.AnaSysW
open Formalism.L2.Th1
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
variable {l ι W}
variable (l ι W)
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}
namespace Formalism.L2.Th1.E.AnaSysW
theorem _root_.solution (hU : Unif l L ι W) :
    A.wpReg W = PowerSeries.map (ι : ℂ →+* ℂ_[l]) (F.pSeries L) := by
  have h1 := F.curve_weierstrass_series_eq (W0 l ι W) L (lattice_model_g2 hU) (lattice_model_g3 hU)
  have h2 := (A.zMap ℂ ℂ_[l] (ι : ℂ →+* ℂ_[l]) (W0 l ι W)).2.2.1
  rw [← h1, h2, lattice_model_map]
end Formalism.L2.Th1.E.AnaSysW
