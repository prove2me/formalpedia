-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FrobFixed.fix_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:59:32.368823+00:00
-- url     : https://prove2.me/submissions/5b8e81d7-5c64-4919-868f-777a2e4dc479

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_dc.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalIdempotentsOfPowPrimeEqSelf
import Theorems.hex_2a.hex_ac.Thm_GlobalTheory_CompanionTheory_FrobFixed_exists_idempotents

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FrobFixed
namespace GlobalTheory.CompanionTheory.FrobFixed
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l) (x : A.A), x ^ l = x → ∃ e : ZMod l → A.A, (haveI : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩; CompleteOrthogonalIdempotents e ∧ ∀ c, e c * (x - (c.val : A.A)) = 0) := by
  intro l _ A x hx
  haveI : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  exact exists_idempotents A.natCast_l x hx
end GlobalTheory.CompanionTheory.FrobFixed
