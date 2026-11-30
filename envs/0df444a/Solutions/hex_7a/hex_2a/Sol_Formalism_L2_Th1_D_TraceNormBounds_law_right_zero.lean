-- Prove2me | solution 1 for Formalism.L2.Th1.D.TraceNormBounds.law_right_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T22:04:12.412868+00:00
-- url     : https://prove2.me/submissions/6ae28c9a-ced4-4562-b51e-286538379a23

import Definitions.hex_6f.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_NormLeInvOfLtOne
import Definitions.hex_76.hex_8c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_CoboundaryCommutesHomomorphism
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_e4.hex_2d.Thm_Formalism_L2_Th1_D_Pair_cc_lgF
import Theorems.hex_2b.hex_dd.Thm_Formalism_L2_Th1_D_Pair_exp_log
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_70.hex_dd.Thm_Formalism_L2_Th1_D_Pair_log_law
import Theorems.hex_8f.hex_4a.Thm_Formalism_L2_Th1_D_TorusDerivation_subst_zero_of_constantCoeff
import Theorems.hex_38.hex_6f.Thm_Formalism_L2_Th1_D_expSpec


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
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 in3 cob UnrOK IsLawOfLog frobVar)
open MvPowerSeries
open Formalism.L2.Th1.D.TraceNormBounds
variable {K : Type} [Field K]
namespace Formalism.L2.Th1.D.TraceNormBounds
theorem _root_.solution {l : ℕ} (hl : 2 ≤ l) {F : MvPowerSeries (Fin 2) K}
    (hF0 : constantCoeff F = 0) (hF : cob F (lgF K l) = 0) {τ : Type} {a : MvPowerSeries τ K}
    (ha : constantCoeff a = 0) : subst ![a, 0] F = a := by
  have h := Pair.log_law hF0 hF ha (map_zero (constantCoeff (σ := τ) (R := K)))
  rw [TorusDerivation.subst_zero_of_constantCoeff _ (Pair.cc_lgF hl), add_zero] at h
  have hc : constantCoeff (subst ![a, 0] F) = 0 :=
    constantCoeff_subst_eq_zero (Pair.hs2 ha (map_zero _))
      (by intro i; fin_cases i <;> simp [ha]) hF0
  have h2 := Pair.exp_log expSpec hl hc
  rw [h, Pair.exp_log expSpec hl ha] at h2
  exact h2.symm
end Formalism.L2.Th1.D.TraceNormBounds
