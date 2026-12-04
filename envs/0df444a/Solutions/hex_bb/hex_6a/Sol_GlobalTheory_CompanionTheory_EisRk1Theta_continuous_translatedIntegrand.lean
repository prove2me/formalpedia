-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisRk1Theta.continuous_translatedIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:06:36.175373+00:00
-- url     : https://prove2.me/submissions/c3359c53-2c58-4901-8ed3-93f68cef8ccd

import Mathlib
import Definitions.hex_9c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_Theta2Integral
import Definitions.hex_83.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatUniformSummableMajorantStatement
import Definitions.hex_fe.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSetIntegralOfContinuousUncurry
import Theorems.hex_ec.hex_71.Thm_GlobalTheory_CompanionTheory_EisRk1Theta_continuous_scal
import Theorems.hex_f3.hex_8e.Thm_GlobalTheory_CompanionTheory_EisRk1Theta_continuous_theta2
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.EisRk1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Adele2 GroundTheory.Automorphic.GodementSection IdeleGroup
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisRk1Theta
variable {K : Type*} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.EisRk1Theta
theorem _root_.solution (w : InfinitePlace K) {Φ : (Fin 2 → 𝔸[K]) → ℂ}
    (hΦ : Φ ∈ schwartzBruhat2 K) (μ : HeckeCharacter K) :
    Continuous (Function.uncurry (translatedIntegrand w Φ μ)) := by
  have hu : Continuous fun x : ({r : ℝ // 0 < r} × GL (Fin 2) 𝔸[K]) × normOneSubgroup K ↦
      (x.2 : IdeleGroup K) := continuous_subtype_val.comp continuous_snd
  have hs : Continuous fun x : ({r : ℝ // 0 < r} × GL (Fin 2) 𝔸[K]) × normOneSubgroup K ↦
      moduleSection w x.1.1 :=
    (continuous_moduleSection w).comp (continuous_fst.comp continuous_fst)
  have hg : Continuous fun x : ({r : ℝ // 0 < r} × GL (Fin 2) 𝔸[K]) × normOneSubgroup K ↦
      x.1.2 := continuous_snd.comp continuous_fst
  exact ((continuous_theta2 hΦ).comp ((continuous_scal.comp (hs.mul hu)).mul hg)).mul
    (continuous_subtype_val.comp (μ.continuous_toIdele.comp hu))
end GlobalTheory.CompanionTheory.EisRk1Theta
