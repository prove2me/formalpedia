-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitDiag.integral_dil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:42:32.216151+00:00
-- url     : https://prove2.me/submissions/68b1da73-1cb0-4eea-8968-4d0822ee5219

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_11.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionTorusEquivariant
import Definitions.hex_f5.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionDiagonal
import Theorems.hex_36.hex_08.Thm_GlobalTheory_CompanionTheory_SplitDiag_map_dil
import Theorems.hex_8b.hex_27.Thm_GlobalTheory_CompanionTheory_SplitGauss_trace_swap
import Theorems.hex_2f.hex_61.Thm_GlobalTheory_CompanionTheory_WeilSplit_norm_pair
import Theorems.hex_c5.hex_cc.Thm_GroundTheory_Automorphic_Measures_modulus_ne_zero
import Theorems.hex_e8.hex_08.Thm_GroundTheory_Global_IdeleClassLimit_smul_def
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_91.hex_ee.Thm_GroundTheory_LocalField_modulus_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitDiag
open Ad3.K.GL2LocalData
open GlobalTheory.CompanionTheory.WeilSplit (norm_pair)
open GlobalTheory.CompanionTheory.SplitGauss (trace_swap)
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.SplitDiag
theorem _root_.solution (χ : AddChar F Circle) {s : F} (hs : s ≠ 0) (G : F × F → ℂ) :
    ∫ u, G u ∂muS χ = ((modulus s : ℝ) : ℂ) * ∫ u, G (s * u.1, u.2) ∂muS χ := by
  have e1 : MeasurableEmbedding (fun x : F => s * x) := (Homeomorph.mulLeft₀ s hs).measurableEmbedding
  have h := (e1.prodMap MeasurableEmbedding.id).integral_map (μ := muS χ) G
  have hm : ((modulus s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast modulus_ne_zero hs
  have h' : ((modulus s : ℝ) : ℂ)⁻¹ * ∫ u, G u ∂muS χ = ∫ u, G (s * u.1, u.2) ∂muS χ := by
    have e2 : Measure.map (Prod.map (fun x : F => s * x) id) (muS χ) = (modulus s)⁻¹ • muS χ :=
      map_dil χ hs
    rw [e2, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul] at h
    push_cast at h
    exact h
  rw [← h', mul_inv_cancel_left₀ hm]
end GlobalTheory.CompanionTheory.SplitDiag
