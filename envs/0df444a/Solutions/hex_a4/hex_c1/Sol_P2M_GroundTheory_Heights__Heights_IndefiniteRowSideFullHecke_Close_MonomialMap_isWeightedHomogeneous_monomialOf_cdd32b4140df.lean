-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_isWeightedHomogeneous_monomialOf_cdd32b4140df
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:40:50.9696+00:00
-- url     : https://prove2.me/submissions/e70af740-36d8-49c0-8a37-843d41537f21

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_da.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PSectionSmall
import Definitions.hex_dd.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_IsWeightedHomogeneousMonomialOf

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.MonomialMap
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.MonomialMap
theorem _root_.solution (μ : Coord n → ℕ) :
    IsWeightedHomogeneous (coordDeg n) (monomialOf μ) (fun k ↦ ∑ i, μ ⟨k, i⟩) := by
  have h := IsWeightedHomogeneous.prod Finset.univ (fun v ↦ (X v : MvPolynomial (Coord n) ℤ) ^ μ v)
    (fun v ↦ μ v • coordDeg n v) (fun v _ ↦ (isWeightedHomogeneous_X ℤ (coordDeg n) v).pow (μ v))
  have hd : (∑ v, μ v • coordDeg n v) = fun k ↦ ∑ i, μ ⟨k, i⟩ := by
    funext k
    rw [Finset.sum_apply, Fintype.sum_sigma]
    simp [coordDeg, Pi.single_apply]
  rw [← hd]
  exact h
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.MonomialMap
