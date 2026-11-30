-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Datum.algO_simple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T23:14:13.774555+00:00
-- url     : https://prove2.me/submissions/d0d80a0f-4301-4cb0-bae3-f340213bdc07

import Mathlib
import Definitions.hex_1a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerAlgO
import Definitions.hex_cb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderFaithfulLattice
import Definitions.hex_b7.hex_97.Def_GroundTheory_Brauer_DoubleCentralizer
import Definitions.hex_e7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfIsSemisimpleRing
import Theorems.hex_70.hex_09.Thm_GlobalTheory_UPel_HT_Datum_center_algO
import Theorems.hex_10.hex_f2.Thm_GlobalTheory_UPel_HT_Datum_isSemisimpleRing_algO
import Theorems.hex_fa.hex_5c.Thm_GlobalTheory_UPel_HT_isSimpleRing_of_isSemisimpleRing
import Theorems.hex_d4.hex_97.Thm_GlobalTheory_UPel_HT_Datum_actF_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.UPel.HT
namespace Datum
theorem _root_.solution (D : Datum p) : IsSimpleRing D.algO := by
  haveI := D.isSemisimpleRing_algO
  apply isSimpleRing_of_isSemisimpleRing
  intro e he hid
  obtain ⟨c, hc⟩ := D.center_algO e e.2 fun h hh => (congrArg Subtype.val (he ⟨h, hh⟩)).symm
  have hcc : c * c = c := by
    apply D.actF_injective
    apply Subtype.ext
    rw [map_mul, Subalgebra.coe_mul, ← hc]
    exact congrArg Subtype.val hid
  have hc01 : c = 0 ∨ c = 1 := by
    rcases eq_or_ne c 0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (mul_left_cancel₀ h0 (hcc.trans (mul_one c).symm))
  rcases hc01 with h0 | h1
  · left; apply Subtype.ext; rw [hc, h0, map_zero]; rfl
  · right; apply Subtype.ext; rw [hc, h1, map_one]; rfl
end Datum
end GlobalTheory.UPel.HT
