-- Prove2me | solution 1 for Formalism.L2.Th1.GD.ToZ.toZ_tensor4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:45:25.039133+00:00
-- url     : https://prove2.me/submissions/a02969c0-a103-4fb7-8a5f-23e92bf719c7

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_c5.hex_31.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Several
import Definitions.hex_8e.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_FacShapeZero
import Definitions.hex_d3.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_HasSubstBlock
import Theorems.hex_71.hex_b1.Thm_Formalism_L2_Th1_GD_ToZ_subst_four
import Theorems.hex_55.hex_55.Thm_Formalism_L2_Th1_GD_ToZ_cc_flin
import Theorems.hex_5c.hex_c8.Thm_Formalism_L2_Th1_GD_ToZ_toZ_flin
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_73.hex_04.Thm_Formalism_L2_Th1_G_cc_toZ
import Theorems.hex_74.hex_a8.Thm_Formalism_L2_Th1_G_mvSubst_subst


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
theorem _root_.solution {n : Type} [Fintype n] {l linv : PowerSeries K} (h : IsLogPair l linv)
    (T : MvPowerSeries n K) (γ : Matrix (Fin 4 × n) (Fin 4 × n) K) :
    toZ linv (MvPowerSeries.subst (Formalism.L2.Th1.E.matCoord l linv (RingHom.id K) γ)
      (Formalism.L2.Th1.E.tensor4 (MvPowerSeries.subst (fun i => Formalism.InvariantFactorPaths.G7.at1 i l) T))) =
      linSub (fun w w' => γ w w') (tens4 T) := by
  obtain ⟨hl0, -, hv0, -, hlv⟩ := h
  have hmc : MvPowerSeries.HasSubst (Formalism.L2.Th1.E.matCoord l linv (RingHom.id K) γ) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun w => cc_flin hl0 hv0 _
  have hat : MvPowerSeries.HasSubst (fun i : n => (Formalism.InvariantFactorPaths.G7.at1 i l : MvPowerSeries n K)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i =>
      PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) l hl0
  have hb : MvPowerSeries.HasSubst (fun w : Fin 4 × n =>
      toZ linv (Formalism.L2.Th1.E.matCoord l linv (RingHom.id K) γ w)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun w =>
      Formalism.L2.Th1.G.cc_toZ hv0 (cc_flin hl0 hv0 _)
  unfold Formalism.L2.Th1.G.toZ
  rw [MvPowerSeries.subst_comp_subst_apply hmc (Formalism.L2.Th1.G.hasSubst_zPt hv0)]
  change MvPowerSeries.subst (fun w : Fin 4 × n =>
      toZ linv (Formalism.L2.Th1.E.matCoord l linv (RingHom.id K) γ w)) _ = _
  unfold Formalism.L2.Th1.E.tensor4 Formalism.L2.Th1.G.linSub Formalism.L2.Th1.G.tens4 Formalism.L2.Th1.G.inBlock
  rw [subst_four hb, subst_four (Formalism.L2.Th1.G.hasSubst_lin _)]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hb' : MvPowerSeries.HasSubst (fun i : n =>
      toZ linv (Formalism.L2.Th1.E.matCoord l linv (RingHom.id K) γ (a, i))) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i =>
      Formalism.L2.Th1.G.cc_toZ hv0 (cc_flin hl0 hv0 _)
  rw [MvPowerSeries.subst_comp_subst_apply hat hb']
  congr 1
  funext i
  unfold Formalism.InvariantFactorPaths.G7.at1
  rw [Formalism.L2.Th1.G.mvSubst_subst hb' (MvPowerSeries.constantCoeff_X i), MvPowerSeries.subst_X hb']
  unfold Formalism.L2.Th1.E.matCoord
  rw [toZ_flin hl0 hv0 hlv,
    ← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' hv0)
      (PowerSeries.HasSubst.of_constantCoeff_zero (Formalism.L2.Th1.G.cc_linForm _)), hlv,
    PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero (Formalism.L2.Th1.G.cc_linForm _))]
  rfl
end Formalism.L2.Th1.GD.ToZ
