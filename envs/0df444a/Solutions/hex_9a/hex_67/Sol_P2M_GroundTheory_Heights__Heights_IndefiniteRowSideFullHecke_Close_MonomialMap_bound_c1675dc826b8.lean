-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_bound_c1675dc826b8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:29:38.717177+00:00
-- url     : https://prove2.me/submissions/c6ecff5b-be1d-4bff-a577-b2587d9ed356

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_da.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PSectionSmall
import Definitions.hex_dd.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_IsWeightedHomogeneousMonomialOf
import Theorems.hex_f4.hex_49.Thm_P2M_GroundTheory_Heights__Heights_SectionSmall_proof_2216872fd496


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
theorem _root_.solution {P : ArithVariety n} {A : HermLine n} {s : IntegralSection P A.deg} (hs : s.SupNormLE A 0)
    {p q : MvPolynomial (Coord n) ℤ} (h : P.mkF p = s.toFun * P.mkF q) {z : Cone n ℂ} (hz : z ∈ P.points ℂ) :
    ‖evalCone z p‖ ≤ ‖evalCone z q‖ * A.metric z := by
  simpa [Real.exp_zero] using (GroundTheory.Heights₂.Heights.SectionSmall.proof ι n P A s).1 0 hs p q h z hz
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.MonomialMap
