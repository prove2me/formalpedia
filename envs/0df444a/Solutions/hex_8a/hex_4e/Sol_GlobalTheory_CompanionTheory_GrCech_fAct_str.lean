-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GrCech.fAct_str
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:32:40.108459+00:00
-- url     : https://prove2.me/submissions/2a442c5c-10f4-4beb-b38c-8d7196298f74

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistable
import Definitions.hex_4b.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemOfMk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrCech
variable {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)}
  {Q : ObjectProperty (Thick (nlFun (dividedPowersBot O) 0 X q (Ideal.Quotient.mk ⊥)))} (hF : IsFil (sP Q) (sFil Q)) {W : X.Opens}
  (hQ : ∀ T, Q T → InU W T) (r : ℕ)
namespace GlobalTheory.CompanionTheory.GrCech
theorem _root_.solution (a : O) (c : HU (grF (nlFun (dividedPowersBot O) 0 X q (Ideal.Quotient.mk ⊥)) r) Q r) :
    fAct hF hQ r (strV q W a) c = a • c := by
  refine mulMor_smul hF r _ a (fun T => sub_mem_of_mk (T := T.obj) ?_) r c
  rw [mk_evLift]
  have e := GlobalTheory.LogCris.evalAt_base q (Ideal.Quotient.mk ⊥) (T.obj.y.1.1) (T.obj.y.1.2) T.obj.y.2 (hQ _ T.property) a
  exact e.trans (T.obj.w a)
end GlobalTheory.CompanionTheory.GrCech
