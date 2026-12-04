-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hodge_DimShift_h0__lift_ae7dd082de0b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:32:49.282368+00:00
-- url     : https://prove2.me/submissions/c50ffbc4-98c3-4468-b63e-42fcbb1fe96b

import Mathlib
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
import Definitions.hex_72.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NaturalDegreeZeroHomologyIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.CompanionTheory.Hodge.Nerve
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.DimShift
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.Hodge.DimShift
theorem _root_.solution (K : CochainComplex (ModuleCat.{0} R) ℕ) {A : ModuleCat.{0} R} (f : A ⟶ K.X 0)
    (hf : f ≫ K.d 0 1 = 0) : ∃ g : A ⟶ K.homology 0, g ≫ h0ι K = f := by
  refine ⟨K.liftCycles f 1 (CochainComplex.next ℕ 0) hf ≫ K.isoHomologyπ₀.hom, ?_⟩
  unfold GlobalTheory.CompanionTheory.Hodge.DimShift.h0ι
  rw [Category.assoc, Iso.hom_inv_id_assoc, HomologicalComplex.liftCycles_i]
end GlobalTheory.CompanionTheory.Hodge.DimShift
