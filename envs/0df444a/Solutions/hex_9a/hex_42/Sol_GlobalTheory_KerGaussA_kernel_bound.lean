-- Prove2me | solution 1 for GlobalTheory.KerGaussA.kernel_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:12:42.770123+00:00
-- url     : https://prove2.me/submissions/5be63d20-852b-4608-bf35-9a6303ed5115

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_2e.hex_59.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_TransportFirstLevel
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_c7.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralOrbitSeriesStatement
import Definitions.hex_3d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KvalGeOrbitGainWithoutOperator
import Theorems.hex_da.hex_b9.Thm_GlobalTheory_KerGaussA_constantCoeff_sumE
import Theorems.hex_7b.hex_91.Thm_GlobalTheory_KerGaussA_exists_root_sq
import Theorems.hex_7a.hex_76.Thm_GlobalTheory_KerGaussA_exists_pi
import Theorems.hex_08.hex_fc.Thm_Formalism_InvariantFactorPaths_G7_equivalence_rules
import Theorems.hex_82.hex_d0.Thm_Formalism_L2_Th1_D_kernelOfF
import Theorems.hex_1e.hex_2e.Thm_Formalism_L2_Th1_D_kurComplete
import Theorems.hex_2d.hex_9b.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_yd_colLen_le
import Theorems.hex_40.hex_62.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_yd_one_le_colLen
import Theorems.hex_8e.hex_43.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_yd_size
import Theorems.hex_b0.hex_b1.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_young_second_row_length_count
import Theorems.hex_2b.hex_93.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_tieFrame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual addC thetaInZ sumE)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob alG capG lsG deLoss dSet lgN DivAB)
open Formalism.GrowthSums (excessGain)
open Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights (young_second_row_length_count yd_size yd_one_le_colLen yd_colLen_le)
open Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel (tieFrame)
open GlobalTheory GlobalTheory.KerGaussA
namespace GlobalTheory.KerGaussA
theorem _root_.solution (l : ℕ) [Fact l.Prime] (ν m N0 N1 : ℕ) [NeZero ν] (hm : m = ν) (σ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l)
    (F be0 : MvPowerSeries (Fin 2) (MaximalUnramifiedExtension l)) (om oms : Fin m → MaximalUnramifiedExtension l)
    (hσ : UnrOK (MaximalUnramifiedExtension l) l σ) (hF : IsLawOfLog l F) (h1 : F1 F be0) (h2 : F2 l σ be0)
    (hO : OwOK (2 * ν) σ om oms) (hT : TrDual (2 * ν) σ om oms)
    (U0 : MvPowerSeries (Bool × Fin m × Fin N0 × Fin N1) ℂ_[l]) (hU : Formalism.DworkPowerSeriesWeights.Integral U0)
    (TT : Finset (ZMod (2 * ν))) (colN : ZMod (2 * ν) → ℕ) (hts : ∀ s, Fin (colN s) → ℕ)
    (hp : ∀ s c, hts s c ≤ N0) (I : ∀ s c, Fin (hts s c) → Fin N1) (n : (ZMod (2 * ν) × Fin N0 × Fin N0) →₀ ℕ) :
    ‖MvPolynomial.coeff n (Formalism.DworkPowerSeriesWeights.frameJet colN hts hp I (thetaInZ (d := 2 * ν) l (MaximalUnramifiedExtension l).subtype σ om oms
        (Formalism.DworkPowerSeriesWeights.mvExp (-(sumE (MvPowerSeries.map (MaximalUnramifiedExtension l).subtype be0))) * U0)))‖ ≤
      (l : ℝ) ^ (-(excessGain (l : ℝ) TT (dSet TT) (fun s => (alG TT colN hts s : ℝ))
        (fun s => (capG TT colN hts s : ℝ)) (deLoss l N0 N1 TT (alG TT colN hts) (lsG TT colN hts)))) := by
  subst hm
  have : CompleteSpace (MaximalUnramifiedExtension l) := Formalism.L2.Th1.D.kurComplete l
  have hb : MvPowerSeries.constantCoeff (MvPowerSeries.map (MaximalUnramifiedExtension l).subtype be0) = 0 := by
    have h0 : MvPowerSeries.constantCoeff be0 = 0 := h1.1 0 (Or.inl rfl)
    rw [MvPowerSeries.constantCoeff_map, h0, map_zero]
  exact (Formalism.L2.Th1.D.kernelOfF l (MaximalUnramifiedExtension l) σ hσ (exists_root_sq l) F hF be0 h1 h2 ℂ_[l] (MaximalUnramifiedExtension l).subtype m N0 N1
    (fun _ => rfl) (exists_pi l) om oms hO hT U0 _ hU (constantCoeff_sumE _ hb)
    ((Formalism.InvariantFactorPaths.G7.equivalence_rules ℂ_[l] _).1 _) TT colN hts hp I n).1
end GlobalTheory.KerGaussA
