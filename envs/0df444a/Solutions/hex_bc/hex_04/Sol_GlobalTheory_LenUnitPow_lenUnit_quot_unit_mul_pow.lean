-- Prove2me | solution 1 for GlobalTheory.LenUnitPow.lenUnit_quot_unit_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:19:13.45284+00:00
-- url     : https://prove2.me/submissions/ef7808fb-c7bd-47ec-a0b6-9242365c6bfc

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenUnitQuotientPrimePowEqExponent
import Theorems.hex_52.hex_08.Thm_GlobalTheory_LenUnitPow_natCast_ne_zero
import Theorems.hex_74.hex_18.Thm_GlobalTheory_LenUnitPow_natCast_not_isUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.SpanRing
open GlobalTheory GlobalTheory.LenUnitPow
variable (l : ℕ) [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
namespace GlobalTheory.LenUnitPow
theorem _root_.solution (w : Oˣ) (m : ℕ) :
    lenUnit (O := O) l (O ⧸ Ideal.span {(w : O) * (l : O) ^ m}) = (m : ℚ) := by
  have h0 := natCast_ne_zero l (O := O)
  have h1 := natCast_not_isUnit l (O := O)
  unfold lenUnit
  change ((Ring.ord O ((w : O) * (l : O) ^ m)).toNat : ℚ) / ((Ring.ord O (l : O)).toNat : ℚ) = m
  rw [Ring.ord_mul_of_isUnit_left w.isUnit, Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero h0),
    Ring.ord_eq_addVal]
  have htop : IsDiscreteValuationRing.addVal O (l : O) ≠ ⊤ := by
    rwa [Ne, IsDiscreteValuationRing.addVal_eq_top_iff]
  have hz : IsDiscreteValuationRing.addVal O (l : O) ≠ 0 := by
    rwa [Ne, IsDiscreteValuationRing.addVal_eq_zero_iff]
  obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.mp htop
  rw [← he] at hz ⊢
  have he0 : (e : ℚ) ≠ 0 := by exact_mod_cast hz
  rw [nsmul_eq_mul, ← Nat.cast_mul, ENat.toNat_coe, ENat.toNat_coe, Nat.cast_mul]
  exact mul_div_cancel_right₀ _ he0
end GlobalTheory.LenUnitPow
