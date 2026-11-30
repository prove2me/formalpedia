-- Prove2me | solution 1 for GlobalTheory.PhiGam.Model.condC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:48:09.618767+00:00
-- url     : https://prove2.me/submissions/a3acfc5d-5691-4d9c-8ec6-a304cf2d4451

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
import Theorems.hex_10.hex_98.Thm_GlobalTheory_PhiGam_Model_nab_coe
import Theorems.hex_e8.hex_91.Thm_GlobalTheory_PhiGam_Model_nab_vinv
import Theorems.hex_d3.hex_47.Thm_GlobalTheory_PhiGam_Model_decomp
import Theorems.hex_66.hex_18.Thm_GlobalTheory_PhiGam_Model_vinv_mem
import Theorems.hex_67.hex_d7.Thm_GlobalTheory_PhiGam_Model_coe_mem
import Theorems.hex_76.hex_18.Thm_GlobalTheory_PhiGam_condC_iff_nab_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Model
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam
variable {k : Type} [Field k]
namespace GlobalTheory.PhiGam.Model
theorem _root_.solution : CondC (lin (gA k)) (lat k (-1)) := by
  rw [condC_iff_nab_mem]
  intro y hy
  obtain ⟨c, b, rfl⟩ := decomp hy
  obtain ⟨b₁, hb₁⟩ := nab_coe (k := k) b
  rw [map_add, map_smul, nab_vinv, hb₁]
  exact Submodule.add_mem _ (Submodule.smul_of_tower_mem _ c vinv_mem) (coe_mem b₁)
end GlobalTheory.PhiGam.Model
