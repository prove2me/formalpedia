-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PolySes.sqMap_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:07:31.218259+00:00
-- url     : https://prove2.me/submissions/53234d0e-21ff-469d-8b2d-5e1f4a089722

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
namespace GlobalTheory.CompanionTheory.PolySes
theorem _root_.solution {T T' : C} (a b : IdF Φ.A) (φ : T ⟶ T') (z : sqM a b T) (y : Φ.A.obj T)
    (h : z.1 = Ideal.Quotient.mk _ y) : (sqMap a b φ z).1 = Ideal.Quotient.mk _ ((Φ.A.map φ).hom y) := by
  obtain ⟨z, hz⟩ := z
  obtain rfl : z = _ := h
  rfl
end GlobalTheory.CompanionTheory.PolySes
