-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Datum.mem_UQpts_starC_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:42:52.191798+00:00
-- url     : https://prove2.me/submissions/1391a755-252a-4cea-b72c-f5fcb9316fcd

import Mathlib
import Definitions.hex_84.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIntMulIntegral
import Definitions.hex_31.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemUQptsStarCIff
import Theorems.hex_b1.hex_87.Thm_GlobalTheory_UPel_HT_Datum_coe_starC
import Theorems.hex_05.hex_ba.Thm_GlobalTheory_LKTrip_mem_uGroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] (D : Datum p)
namespace GlobalTheory.UPel.HT
namespace Datum
theorem _root_.solution (x : D.endOˣ × ℚˣ) :
    x ∈ GlobalTheory.LKTrip.UQpts D.starC ↔ ∀ v w : D.VQ,
      D.EFQ (((x.1 : D.endO) : Module.End ℚ D.VQ) v) (((x.1 : D.endO) : Module.End ℚ D.VQ) w) =
        (x.2 : ℚ) * D.EFQ v w := by
  obtain ⟨g, c⟩ := x
  rw [GlobalTheory.LKTrip.UQpts, GlobalTheory.LKTrip.mem_uGroup]
  have e : (g : D.endO) * (D.starC g).unop = algebraMap ℚ D.endO c ↔
      (D.starC g).unop * (g : D.endO) = algebraMap ℚ D.endO c := by
    constructor
    · intro h
      have : (D.starC g).unop = (g⁻¹ : D.endOˣ) * algebraMap ℚ D.endO c := by
        rw [← h, Units.inv_mul_cancel_left]
      rw [this, ← Algebra.commutes, mul_assoc, Units.inv_mul, mul_one]
    · intro h
      have : (D.starC g).unop = algebraMap ℚ D.endO c * (g⁻¹ : D.endOˣ) := by
        rw [← h, Units.mul_inv_cancel_right]
      rw [this, Algebra.commutes, ← mul_assoc, Units.mul_inv, one_mul]
  refine e.trans ⟨fun h v w => ?_, fun h => Subtype.ext (D.end_ext fun v w => ?_)⟩
  · have h' := congrArg (fun k : D.endO => D.EFQ ((k : Module.End ℚ D.VQ) v) w) h
    simpa [D.coe_starC, D.EFQ_adjE_left, Algebra.algebraMap_eq_smul_one] using h'
  · simpa [D.coe_starC, D.EFQ_adjE_left, Algebra.algebraMap_eq_smul_one] using h v w
end Datum
end GlobalTheory.UPel.HT
