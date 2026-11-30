-- Prove2me | solution 1 for Formalism.L2.Th1.GD.GramFrameCompositionLinFacts.pair_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:15:59.238053+00:00
-- url     : https://prove2.me/submissions/78d0c2e4-8da8-4623-8ef3-d07e8d5f2e58

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_43.hex_f7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
import Theorems.hex_57.hex_92.Thm_Formalism_L2_Th1_GD_GramFrameCompositionLinFacts_inBlock_C
import Theorems.hex_39.hex_d0.Thm_Formalism_L2_Th1_GD_GramFrameCompositionLinFacts_inBlock_X
import Theorems.hex_df.hex_74.Thm_Formalism_L2_Th1_GD_GramFrameCompositionLinFacts_inBlock_sum
import Theorems.hex_e4.hex_2f.Thm_Formalism_L2_Th1_GD_GramFrameCompositionLinFacts_pair_row
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_ec.hex_29.Thm_Formalism_L2_Th1_G_PairedSquareConstantCoefficients_inBlock_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.C
open Formalism.L2.Th1.G
open Formalism.L2.Th1.G.PairedSquareConstantCoefficients
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.Th1.GD.GramFrameCompositionLinFacts
variable {K : Type} [Field K]
namespace Formalism.L2.Th1.GD.GramFrameCompositionLinFacts
theorem _root_.solution {H : Type} [Fintype H] [DecidableEq H] {N0 N1 : ℕ} (u : H → K) :
    (∑ x : Fin 4 × ((Bool × H) × Fin N0 × Fin N1), ∑ y : Fin 4 × ((Bool × H) × Fin N0 × Fin N1),
      MvPowerSeries.C
        (if x.1 = y.1 ∧ x.2.1.2 = y.2.1.2 ∧ x.2.2 = y.2.2 ∧ x.2.1.1 ≠ y.2.1.1 then u x.2.1.2 else 0) *
        MvPowerSeries.X x * MvPowerSeries.X y :
      MvPowerSeries (Fin 4 × ((Bool × H) × Fin N0 × Fin N1)) K) =
      MvPowerSeries.C 2 * ∑ a : Fin 4, inBlock a (betaPair H N0 N1 u) := by
  simp only [pair_row]
  unfold betaPair
  simp only [inBlock_sum, inBlock_mul, inBlock_C, inBlock_X]
  rw [show (MvPowerSeries.C 2 : MvPowerSeries (Fin 4 × ((Bool × H) × Fin N0 × Fin N1)) K) = 2 from map_ofNat _ 2]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.mul_sum, ← Finset.sum_add_distrib, Bool.not_true, Bool.not_false]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun p0 _ => Finset.sum_congr rfl fun p1 _ => ?_
  ring
end Formalism.L2.Th1.GD.GramFrameCompositionLinFacts
