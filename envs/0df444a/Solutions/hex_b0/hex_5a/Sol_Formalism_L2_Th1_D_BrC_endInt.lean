-- Prove2me | solution 1 for Formalism.L2.Th1.D.BrC.endInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:09:44.596908+00:00
-- url     : https://prove2.me/submissions/1657b250-9f56-4c99-88e0-2f90de6650f4

import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_76.hex_8c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_CoboundaryCommutesHomomorphism
import Definitions.hex_02.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementC
import Definitions.hex_4a.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversal
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_ConstantCoeffVecConsPairEqZero
import Definitions.hex_5f.hex_df.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_Closure
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds
import Theorems.hex_d5.hex_7a.Thm_Formalism_L2_Th1_D_BrC_logPair
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_90.hex_c9.Thm_Formalism_L2_Th1_C_Pts_constantCoeff_subst
import Theorems.hex_88.hex_1a.Thm_Formalism_L2_Th1_D_mulSpec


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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 in3 cob UnrOK IsLawOfLog)
open Formalism.L2.Th1.D.BrC
variable {K : Type} [NormedField K] [IsUltrametricDist K]
variable [CharZero K]
namespace Formalism.L2.Th1.D.BrC
theorem _root_.solution {l : ℕ} {σ : K →+* K} (hU : UnrOK K l σ) {α : K} (hα : ‖α‖ ≤ 1)
    (hs : σ (σ α) = α) : C.EndInt (Formalism.G.unitBall K) (lgF K l) (expF K l) α := by
  have hl : 2 ≤ l := by have := hU.2.1; omega
  obtain ⟨hLP0, -, hLP2, -, hLP4⟩ := logPair (K := K) hl
  have hgc : MvPowerSeries.constantCoeff (PowerSeries.C α * lgF K l) = 0 := by
    change PowerSeries.constantCoeff _ = 0
    simp [hLP0]
  have hg : PowerSeries.HasSubst (PowerSeries.C α * lgF K l) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hgc
  have he : PowerSeries.HasSubst (expF K l) := PowerSeries.HasSubst.of_constantCoeff_zero' hLP2
  have hmul : IsMul l α (mulS K l α) := by
    refine ⟨?_, ?_⟩
    · change MvPowerSeries.constantCoeff (PowerSeries.subst (PowerSeries.C α * lgF K l) (expF K l)) = 0
      rw [PowerSeries.constantCoeff_subst hg]
      apply finsum_eq_zero_of_forall_eq_zero
      intro d
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp [hLP2]
      · simp [map_pow, hgc, hd.ne']
    · rw [mulS, ← PowerSeries.subst_comp_subst_apply he hg, hLP4, PowerSeries.subst_X hg]
  intro n
  exact (mulSpec K l σ hU α).2.2 hα hs _ hmul n
end Formalism.L2.Th1.D.BrC
