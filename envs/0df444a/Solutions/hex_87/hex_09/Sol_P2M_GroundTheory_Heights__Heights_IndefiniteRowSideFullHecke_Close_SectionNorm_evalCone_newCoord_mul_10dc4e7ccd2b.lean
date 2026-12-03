-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_evalCone_newCoord_mul_10dc4e7ccd2b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T22:57:49.571667+00:00
-- url     : https://prove2.me/submissions/60bc67d9-4437-4435-a012-c032d6872aec

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_42.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FiniteTwistsDegreeFormOfFirst
import Theorems.hex_21.hex_59.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_evalCone_liftOld_6c9ccf548a2b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionNorm
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {P : ArithVariety n}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionNorm
theorem _root_.solution (D : GroundTheory.Heights₂.Heights.AddBlockData P) (w : Cone D.extSizes ℂ)
    (j : Fin (D.size + 1)) (f : MvPolynomial (Coord n) ℤ) :
    evalCone w (X (D.newCoord j) * D.liftOld f) = D.newPart w j * evalCone (D.basePart₂ w) f := by
  rw [← evalCone_liftOld]
  simp only [evalCone, eval₂_mul, eval₂_X]
  rfl
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionNorm
