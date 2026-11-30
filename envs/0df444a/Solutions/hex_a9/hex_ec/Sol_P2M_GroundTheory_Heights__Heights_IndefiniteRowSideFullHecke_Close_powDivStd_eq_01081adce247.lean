-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_powDivStd_eq_01081adce247
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:27:29.20481+00:00
-- url     : https://prove2.me/submissions/6d79eab9-84de-441f-88d6-7d6aba17e34a

import Mathlib
import Definitions.hex_22.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Objects
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_64.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_OneBlockIdealEqComapProjIdeal
import Theorems.hex_2a.hex_07.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_hermLine_eq_of_a037cafb6bb9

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
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
omit [DecidableEq ι]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
theorem _root_.solution (M : HermLine n) (k : ℕ) :
    powDivStd M k = (M.pow k).mul (HermLine.standard n).inv := by
  refine hermLine_eq_of ?_ ?_
  · funext b
    change (k : ℤ) * M.deg b - 1 = k • M.deg b + -1
    rw [nsmul_eq_mul, sub_eq_add_neg]
  · funext z
    change M.metric z ^ k / (HermLine.standard n).metric z =
      M.metric z ^ k * ((HermLine.standard n).metric z)⁻¹
    rw [div_eq_mul_inv]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
