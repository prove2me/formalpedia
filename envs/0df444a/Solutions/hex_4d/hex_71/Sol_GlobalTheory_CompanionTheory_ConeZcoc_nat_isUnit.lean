-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeZcoc.nat_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:42:38.293795+00:00
-- url     : https://prove2.me/submissions/1f53279f-b444-4b52-ac38-66aa001f0614

import Mathlib
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_cf.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedLogMultiplicativeStatement
import Definitions.hex_4b.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdealStatement
import Definitions.hex_b8.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeZcoc
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
  {C : Type 1} [Category.{0} C] {g : C ⥤ Thick (smFun X q)} {D : E.LineData X}
namespace GlobalTheory.CompanionTheory.ConeZcoc
theorem _root_.solution (T : Thick (smFun X q)) (n : ℕ) (hn : n ≠ 0) : IsUnit (n : T.B) := by
  have h : IsUnit (n : K) := (Nat.cast_ne_zero.2 hn).isUnit
  have := h.map T.i
  rwa [map_natCast] at this
end GlobalTheory.CompanionTheory.ConeZcoc
