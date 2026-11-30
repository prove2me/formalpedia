-- Prove2me | solution 1 for Formalism.L2.Th1.GD.ToZ.toZ_flin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:23:25.298353+00:00
-- url     : https://prove2.me/submissions/4bdd1d17-d648-4809-b7fa-6c7d11cc1fb3

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_c5.hex_31.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Several
import Definitions.hex_8e.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_FacShapeZero
import Definitions.hex_d3.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_HasSubstBlock
import Theorems.hex_41.hex_d6.Thm_Formalism_L2_Th1_GD_ToZ_cc_logForm
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_74.hex_a8.Thm_Formalism_L2_Th1_G_mvSubst_subst
import Theorems.hex_93.hex_09.Thm_Formalism_L2_Th1_G_toZHom_apply
import Theorems.hex_fa.hex_6d.Thm_Formalism_L2_Th1_G_toZ_subst_X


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
theorem _root_.solution {m : Type} [Fintype m] {l linv : PowerSeries K}
    (hl0 : PowerSeries.constantCoeff l = 0) (hv0 : PowerSeries.constantCoeff linv = 0)
    (hlv : PowerSeries.subst linv l = PowerSeries.X) (c : m → K) :
    toZ linv (flin l linv c (fun w' => (MvPowerSeries.X w' : MvPowerSeries m K))) =
      PowerSeries.subst (∑ x, MvPowerSeries.C (c x) * MvPowerSeries.X x : MvPowerSeries m K) linv := by
  have e : toZ linv (∑ j, MvPowerSeries.C (c j) *
      PowerSeries.subst (MvPowerSeries.X j : MvPowerSeries m K) l : MvPowerSeries m K) =
      ∑ x, MvPowerSeries.C (c x) * MvPowerSeries.X x := by
    rw [← Formalism.L2.Th1.G.toZHom_apply hv0, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, MvPowerSeries.c_eq_algebraMap, AlgHom.commutes, Formalism.L2.Th1.G.toZHom_apply,
      Formalism.L2.Th1.G.toZ_subst_X hv0, hlv,
      PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero (MvPowerSeries.constantCoeff_X j))]
  rw [← e]
  exact Formalism.L2.Th1.G.mvSubst_subst (Formalism.L2.Th1.G.hasSubst_zPt hv0) (cc_logForm hl0 c) linv
end Formalism.L2.Th1.GD.ToZ
