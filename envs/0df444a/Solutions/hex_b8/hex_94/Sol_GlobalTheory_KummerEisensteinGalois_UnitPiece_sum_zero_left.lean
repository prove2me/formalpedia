-- Prove2me | solution 1 for GlobalTheory.KummerEisensteinGalois.UnitPiece.sum_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:33:55.970799+00:00
-- url     : https://prove2.me/submissions/07de3a16-35bd-4038-bf16-263f06c134e4

import Mathlib
import Definitions.hex_f5.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveCharDoubleSumPrimePowEvalStatement
import Definitions.hex_df.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefPosEqZero
import Theorems.hex_0c.hex_3b.Thm_GlobalTheory_KummerEisensteinGalois_UnitPiece_sum_affine
import Theorems.hex_64.hex_e7.Thm_GlobalTheory_KummerEisensteinGalois_UnitPiece_isUnit_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UnitPiece
variable {K : Type} [Field K] [CharZero K]
omit [CharZero K]
namespace GlobalTheory.KummerEisensteinGalois.UnitPiece
theorem _root_.solution (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (ψ : DirichletCharacter K (p ^ m))
    (hψ : ψ.IsPrimitive) (f : ZMod (p ^ m) → K) (g : ZMod (p ^ m) → ZMod (p ^ m) → K) :
    ∑ u ∈ primeTo p m, ∑ a : ZMod (p ^ m), ∑ v ∈ primeTo p m, ∑ b : ZMod (p ^ m),
      ψ (u * b - a * v) * (f u * g v b) = 0 := by
  refine sum_eq_zero fun u _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun v hv => ?_
  rw [sum_comm]
  refine sum_eq_zero fun b _ => ?_
  rw [← sum_mul, ← zero_mul (f u * g v b), ← sum_affine p m hm ψ hψ (-v) (u * b) (isUnit_of_mem p m hv).neg]
  congr 1
  exact sum_congr rfl fun a _ => by congr 1; ring
end GlobalTheory.KummerEisensteinGalois.UnitPiece
