-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_genMat0Fr_eq_map_5091fddf95c9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:42:05.868694+00:00
-- url     : https://prove2.me/submissions/e18e6322-e59b-41b5-acb8-2aad9ca37e97

import Mathlib
import Definitions.hex_b0.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ObjectsTied
import Definitions.hex_52.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PGenLeadMinorNeZero
import Definitions.hex_f4.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_GenMat0FrEqMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
theorem _root_.solution (F : Type) [Field F] (Ψ : Type) (n j : ℕ) (τ : Ψ) :
    genMat0Fr F Ψ n j τ = (algebraMap (MvPolynomial (Ψ × Fin n × Fin n) F) (GenFrac F Ψ n)).mapMatrix
      (Matrix.of fun (p q : Fin n) => if (p : ℕ) < j ∧ j ≤ (q : ℕ) then 0 else
        (X (τ, p, q) : MvPolynomial (Ψ × Fin n × Fin n) F)) := by
  ext p q
  simp only [genMat0Fr, genMatFr, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp
end GroundTheory.Heights₂.Heights.LowerBoundFree
