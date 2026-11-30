-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_gaussMeasure_eq_1a7bc834dc20
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:40:34.515603+00:00
-- url     : https://prove2.me/submissions/f9f0d6b4-fe7f-486e-80b5-4ed167423b56

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_89.hex_86.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_SupStMonoNormSqPos
import Definitions.hex_bd.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_GaussSt
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_76.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStE
import Definitions.hex_49.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMonomialDegree
import Theorems.hex_01.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_card_ix_dfe41cf77e44
import Theorems.hex_87.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_sum_ix_norm_bfc89c9bf561
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory Module
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
theorem _root_.solution (D : ℕ) :
    gaussMeasure (Ix (Fin (D + 1))) = (gaussC (D + 1)).map (ptEquiv D) := by
  have hmp : MeasurePreserving (ptEquiv D) volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Ix (Fin (D + 1)) => ℂ) (blockEquiv D)
  ext s hs
  rw [Measure.map_apply (ptEquiv D).measurable hs, gaussMeasure, gaussC, withDensity_apply _ hs,
    withDensity_apply _ ((ptEquiv D).measurable hs), ← hmp.map_eq,
    setLIntegral_map hs (by fun_prop) (ptEquiv D).measurable]
  refine lintegral_congr fun w => ?_
  rw [sum_ix_norm, card_ix, zpow_neg, zpow_natCast]
end GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
