-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FRootCls.primRes_zetaX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:05:27.522171+00:00
-- url     : https://prove2.me/submissions/d6773c81-241a-4557-9ba3-5dfe31dc30cd

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_55.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimResZetaX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FRootCls
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace GlobalTheory.CompanionTheory.FRootCls
theorem _root_.solution (r : Roots l) (M : Model l K) (n : ℕ) (A : PAlg l) (y : M.P.obj A) :
    primRes (geomPt M A y) (r.zetaX M n) = r.zeta A n := by
  refine Subtype.ext ?_
  change (geomPt M A y).appTop.hom ((pullback.snd _ _ : gb M ⟶ Spec (CommRingCat.of (PadicAlgCl l))).appTop.hom (toΓ _ (r.ρ n).1)) =
    toΓ A.Ug (kb A (r.ρ n).1)
  rw [← toΓ_nat (kb A), ← geomPt_snd M A y, Scheme.Hom.comp_appTop]
  rfl
end GlobalTheory.CompanionTheory.FRootCls
