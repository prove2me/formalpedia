-- Prove2me | solution 1 for GlobalTheory.Et.FreeCech.exactAt_pts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:54:21.534371+00:00
-- url     : https://prove2.me/submissions/59de249c-bc49-474a-a4dd-f410b3893e00

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_77.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CechAcyclic
import Definitions.hex_a3.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeOnCechNerveExactAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian Simplicial GlobalTheory.Et
universe v u
noncomputable section
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.FreeCech
variable {U V : Scheme.{0}} (π : V ⟶ U) (W : Scheme.{0})
namespace GlobalTheory.Et.FreeCech
theorem _root_.solution (R : Type) [CommRing R] (k : ℕ) :
    ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{1} (ULift.{1} R))).obj
      (((Arrow.mk π).cechNerve ⋙ pts W) ⋙ ModuleCat.free (ULift.{1} R))).ExactAt (k + 1) := by
  let ed := (Arrow.AugmentedCechNerve.extraDegeneracy (Arrow.mk (toImg π W)) (split π W)).map
    (ModuleCat.free (ULift.{1} R))
  let h := ed.homotopyEquiv
  haveI := h.quasiIso_hom
  have h1 := (exactAt_iff_of_quasiIsoAt h.hom (k + 1)).2 (ChainComplex.exactAt_succ_single_obj _ _)
  exact h1.of_iso ((AlgebraicTopology.alternatingFaceMapComplex _).mapIso
    (Functor.isoWhiskerRight (cechIso π W) _)).symm
end GlobalTheory.Et.FreeCech
