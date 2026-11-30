-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FixW.natCast_val_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:53:37.490083+00:00
-- url     : https://prove2.me/submissions/279c9166-a80d-44ec-b1d0-571c015aa88f

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_dc.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalIdempotentsOfPowPrimeEqSelf
import Definitions.hex_88.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemFixedIffIdempotentSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FixW
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
local notation "τ" => WittVector.teichmuller l
namespace GlobalTheory.CompanionTheory.FixW
theorem _root_.solution (n m : ℕ) [NeZero (l ^ n)] :
    ((((m : ZMod (l ^ n)).val : ℕ)) : A.Wn n) = (m : A.Wn n) := by
  have h0 : ((l ^ n : ℕ) : A.Wn n) = 0 := by
    have : ((l ^ n : ℕ) : A.Wn n) = Ideal.Quotient.mk _ ((l : A.W) ^ n) := by
      rw [Nat.cast_pow, map_pow, map_natCast]
    rw [this]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div m (l ^ n)]
  rw [Nat.cast_add, Nat.cast_mul, h0, zero_mul, add_zero]
end GlobalTheory.CompanionTheory.FixW
