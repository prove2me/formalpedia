-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_secFun_monoForm_8fe4b52fd173
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:25:24.296794+00:00
-- url     : https://prove2.me/submissions/bdc2bbf3-bdd3-466e-a80a-aea281f78637

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_89.hex_86.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_SupStMonoNormSqPos
import Definitions.hex_bd.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_GaussSt
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_76.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStE
import Definitions.hex_49.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMonomialDegree
import Theorems.hex_87.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_aeval_monoZ
import Theorems.hex_f1.hex_f2.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_eval_map_int
import Theorems.hex_db.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_secFun_map_intQ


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
theorem _root_.solution (D n : ℕ) (i : Fin (Finset.Nat.antidiagonalTuple (D + 1) n).card)
    (z : Ix (Fin (D + 1)) → ℂ) : secFun (monoForm D n i) z = monoC (adtEnum D n i) (z ∘ blockEquiv D) := by
  rw [monoForm, secFun_map_intQ, eval_map_int, aeval_rename, aeval_monoZ]
  rfl
end GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
