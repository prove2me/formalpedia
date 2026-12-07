-- Prove2me | solution 1 for GlobalTheory.AinfK.dvd_thetaK_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:37:20.366736+00:00
-- url     : https://prove2.me/submissions/0d1058d2-cb18-4a81-8dc7-2228c15e992d

import Mathlib
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOfRoot
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Theorems.hex_ef.hex_a3.Thm_GlobalTheory_AinfK_thetaK_inA
import Theorems.hex_4c.hex_29.Thm_GlobalTheory_AinfK_thetaK_inO
import Theorems.hex_28.hex_3c.Thm_GlobalTheory_AinfK_exists_teich_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKReal GlobalTheory.Prism IsLocalRing Formalism.BasicNotions.Examples₂.LB
open scoped Formalism.Per TensorProduct
open GlobalTheory GlobalTheory.AinfK
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
variable {K}
variable {π : ↥(OL K)} (hπ : Irreducible π)
include hπ
namespace GlobalTheory.AinfK
theorem _root_.solution (x : AK K) : intToOC K π ∣ thetaK K x - (red K x).untilt := by
  obtain ⟨y, hy⟩ := exists_teich_add hπ x
  refine ⟨thetaK K y, ?_⟩
  conv_lhs => enter [1]; rw [hy]
  rw [map_add, map_mul, thetaK_inA, thetaK_inO, WittVector.fontaineTheta_teichmuller, add_sub_cancel_left]
end GlobalTheory.AinfK
