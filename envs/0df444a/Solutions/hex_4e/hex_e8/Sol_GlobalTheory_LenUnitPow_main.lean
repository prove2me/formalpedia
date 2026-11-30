-- Prove2me | solution 1 for GlobalTheory.LenUnitPow.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:28:16.1583+00:00
-- url     : https://prove2.me/submissions/b478a5fb-28e5-4757-802e-4d165992d40e

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenUnitQuotientPrimePowEqExponent
import Theorems.hex_bc.hex_04.Thm_GlobalTheory_LenUnitPow_lenUnit_quot_unit_mul_pow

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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (w : Oˣ) (m : ℕ),
    lenUnit (O := O) l (O ⧸ Ideal.span {(w : O) * (l : O) ^ m}) = (m : ℚ) :=
  fun l _ _ _ _ _ _ _ w m => lenUnit_quot_unit_mul_pow l w m
end GlobalTheory.LenUnitPow
