-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_exists_chartForms_iff_isFormSystem_dbcb7a970c37
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:33:42.302928+00:00
-- url     : https://prove2.me/submissions/97285255-e1a1-4246-973c-585eed0fd244

import Mathlib
import Definitions.hex_22.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Objects
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem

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
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {P : ArithVariety n}
open _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
theorem _root_.solution (D : _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData P) (d : ι → ℕ)
    (g : ((k : ι) → Fin (n k + 1)) → Fin (D.m + 1) → MvPolynomial (Coord n) ℤ) :
    (∃ G : ChartForms D, G.d = d ∧ G.g = g) ↔ (toObjects D).IsFormSystem d g := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    exact G.isFormSystem
  · intro h
    exact ⟨ChartForms.ofToObjects h, rfl, rfl⟩
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
