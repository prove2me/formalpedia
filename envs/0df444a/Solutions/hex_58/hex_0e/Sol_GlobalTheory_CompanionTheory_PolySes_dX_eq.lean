-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PolySes.dX_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:07:28.285575+00:00
-- url     : https://prove2.me/submissions/dd55b0aa-fe4e-4566-9aa6-41a8ebe82de3

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolySes
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
variable (Q : Poly Φ) {a b : ℤ → IdF Φ.A} {r : ℤ}
namespace GlobalTheory.CompanionTheory.PolySes
theorem _root_.solution (h₁ : Q.Crit a r) (h₂ : Q.Crit a (r - 1)) (h₃ : Q.Crit b r) (h₄ : Q.Crit b (r - 1)) {T : C}
    (x : sqM (a r) (b r) (Q.P T)) (z : sqM (a (r - 1)) (b (r - 1)) (Q.P T)) (c : ℕ →₀ Φ.A.obj T)
    (hx : x.1 = Ideal.Quotient.mk _ (ev Q T c)) (hz : z.1 = Ideal.Quotient.mk _ (ev Q T (sh c))) :
    dX Q h₁ h₂ h₃ h₄ T x = z := by
  refine Subtype.ext ?_
  rw [hz]
  exact wd Q h₃ h₄ ((rep_eq Q _ _ x).symm.trans hx)
end GlobalTheory.CompanionTheory.PolySes
