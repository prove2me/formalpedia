-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Hgt.tauM_inv_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:56:59.378121+00:00
-- url     : https://prove2.me/submissions/37117b2d-d893-45ed-be0b-2c69ed4847d9

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_b0.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Hgt
variable {n : ℕ}
variable {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
  [IsFractionRing O L]
namespace GlobalTheory.CompanionTheory.Jp.Hgt
theorem _root_.solution (w : Lˣ) :
    ((tauM (n := n) w)⁻¹).1 = fromBlocks 1 0 0 (diagonal fun _ => ((w⁻¹ : Lˣ) : L)) := by
  first
  | (show fromBlocks ((1 : GL (Fin n) L)⁻¹).1
        (-(((1 : GL (Fin n) L)⁻¹).1 * 0 * ((GlobalTheory.CompanionTheory.Jp.scM w)⁻¹).1)) 0
        ((GlobalTheory.CompanionTheory.Jp.scM w)⁻¹).1 = _
     simp only [inv_one, Units.val_one, mul_zero, zero_mul, neg_zero]
     congr 1
     simp [GlobalTheory.CompanionTheory.Jp.scM, Matrix.scalar_apply])
  | simp [GlobalTheory.CompanionTheory.Jp.tauM, GlobalTheory.CompanionTheory.Jp.pM, GlobalTheory.CompanionTheory.Jp.scM,
      Matrix.scalar_apply]
end GlobalTheory.CompanionTheory.Jp.Hgt
