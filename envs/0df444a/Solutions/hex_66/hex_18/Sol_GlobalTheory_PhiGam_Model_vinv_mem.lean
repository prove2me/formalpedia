-- Prove2me | solution 1 for GlobalTheory.PhiGam.Model.vinv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:01:57.31078+00:00
-- url     : https://prove2.me/submissions/0ef915dd-000e-4534-a76d-0fa6ea6db969

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
import Theorems.hex_77.hex_fa.Thm_GlobalTheory_PhiGam_Model_mem_lat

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
theorem _root_.solution : (vv k)⁻¹ ∈ lat k (-1) := mem_lat.mpr ⟨1, by rw [map_one, one_mul, zpow_neg_one]⟩
end GlobalTheory.PhiGam.Model
