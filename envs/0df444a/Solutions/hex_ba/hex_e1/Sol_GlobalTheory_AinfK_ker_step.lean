-- Prove2me | solution 1 for GlobalTheory.AinfK.ker_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:39:19.025824+00:00
-- url     : https://prove2.me/submissions/ab99986b-c036-42df-9ab9-312361e38d38

import Mathlib
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOfRoot
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Theorems.hex_4c.hex_29.Thm_GlobalTheory_AinfK_thetaK_inO
import Theorems.hex_28.hex_3c.Thm_GlobalTheory_AinfK_exists_teich_add
import Theorems.hex_a6.hex_d5.Thm_GlobalTheory_AinfK_dvd_thetaK_sub
import Theorems.hex_f4.hex_eb.Thm_GlobalTheory_AinfK_thetaK_eta
import Theorems.hex_21.hex_64.Thm_GlobalTheory_TiltAlgClosed_dvd_of_untilt_dvd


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
variable {π : ↥(OL K)} (hπ : Irreducible π) {p : OCb l} (hp : p.untilt = intToOC K π)
include hπ hp
namespace GlobalTheory.AinfK
theorem _root_.solution {x : AK K} (hx : thetaK K x = 0) :
    ∃ z y, thetaK K y = 0 ∧ x = eta π p * z + inO K π * y := by
  have h1 := dvd_thetaK_sub hπ x
  rw [hx, zero_sub, dvd_neg, ← hp] at h1
  obtain ⟨z, hz⟩ := GlobalTheory.TiltAlgClosed.dvd_of_untilt_dvd h1
  obtain ⟨y, hy⟩ := exists_teich_add hπ x
  rw [hz, map_mul, map_mul] at hy
  have e : x = eta π p * inA K (WittVector.teichmuller l z) + inO K π * (inA K (WittVector.teichmuller l z) + y) := by
    rw [hy, eta]; ring
  refine ⟨_, _, ?_, e⟩
  have h2 := congrArg (thetaK K) e
  rw [hx, map_add, map_mul, map_mul, thetaK_eta hp, zero_mul, zero_add, thetaK_inO] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left ((map_ne_zero_iff _ (intToOC_injective K)).2 hπ.ne_zero)
end GlobalTheory.AinfK
