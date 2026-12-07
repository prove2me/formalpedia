-- Prove2me | solution 1 for GlobalTheory.AinfK.isUnit_iff_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:37:23.732549+00:00
-- url     : https://prove2.me/submissions/9df12fc3-1fcc-4e50-88ff-1b460a5caf16

import Mathlib
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOfRoot
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Theorems.hex_72.hex_dd.Thm_GlobalTheory_AinfK_red_surjective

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
namespace GlobalTheory.AinfK
theorem _root_.solution (x : AK K) : IsUnit x ↔ IsUnit (red K x) := by
  refine ⟨fun h => h.map _, fun h => ?_⟩
  obtain ⟨π, hπ⟩ := exists_unif (K := K)
  have := complete_pi hπ
  obtain ⟨u, hu⟩ := h.exists_right_inv
  obtain ⟨y, rfl⟩ := red_surjective K u
  have hm : x * y - 1 ∈ Ideal.span {inO K π} := by
    rw [← ker_red hπ, RingHom.mem_ker, map_sub, map_mul, hu, map_one, sub_self]
  have h1 := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ hm) 1
  rw [mul_one, sub_add_cancel] at h1
  exact isUnit_of_mul_isUnit_left h1
end GlobalTheory.AinfK
