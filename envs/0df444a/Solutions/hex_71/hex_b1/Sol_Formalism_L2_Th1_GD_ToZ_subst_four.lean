-- Prove2me | solution 1 for Formalism.L2.Th1.GD.ToZ.subst_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:34:26.860483+00:00
-- url     : https://prove2.me/submissions/e9e48b83-f455-41c7-af75-6cf944bdaee2

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_c5.hex_31.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Several
import Definitions.hex_8e.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_FacShapeZero
import Definitions.hex_d3.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_HasSubstBlock
import Theorems.hex_a6.hex_14.Thm_Formalism_L2_Th1_GD_ToZ_hasSubst_block
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.C
open Formalism.L2.Th1.G (linSub toZ phSum tens4 inBlock)
open Formalism.G (unitBall)
open Formalism.L2.Th1.GD.ToZ
variable {K : Type} [Field K]
namespace Formalism.L2.Th1.GD.ToZ
theorem _root_.solution {n m : Type} [Finite n] {b : Fin 4 × n → MvPowerSeries m K}
    (hb : MvPowerSeries.HasSubst b) (f : MvPowerSeries n K) :
    MvPowerSeries.subst b
      (∏ a : Fin 4, MvPowerSeries.subst
        (fun i => (MvPowerSeries.X (a, i) : MvPowerSeries (Fin 4 × n) K)) f) =
      ∏ a : Fin 4, MvPowerSeries.subst (fun i => b (a, i)) f := by
  rw [← MvPowerSeries.substAlgHom_apply hb, map_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_comp_subst_apply (hasSubst_block a) hb]
  congr 1
  funext i
  exact MvPowerSeries.subst_X hb (a, i)
end Formalism.L2.Th1.GD.ToZ
