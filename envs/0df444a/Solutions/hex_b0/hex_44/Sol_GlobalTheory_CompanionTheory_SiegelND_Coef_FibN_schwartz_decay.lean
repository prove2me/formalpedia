-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelND.Coef.FibN.schwartz_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:07:34.04669+00:00
-- url     : https://prove2.me/submissions/a11ec6fc-8af0-476f-8d77-1a5b3e1a2ed6

import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_50.hex_92.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitsOpenEmbeddingLocalTensor
import Definitions.hex_b8.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatricesLocallyCompactBorel
import Definitions.hex_11.hex_63.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramRightActionIdentities
import Definitions.hex_3a.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyRealStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_5e.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdeleHaarMapEqScaledVolumeStatement
import Definitions.hex_6c.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUniqueSquareRootNearOneStatement
import Definitions.hex_49.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformLowerBoundNearInjectiveStatement
import Definitions.hex_0e.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralUniformNearParameterStatement
import Definitions.hex_e8.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBumpWithNonzeroIntegralStatement
import Definitions.hex_15.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGramFibrationUniqueStatement
import Definitions.hex_75.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanGramFibreMeasureFormula
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef
open scoped TensorProduct ENNReal NNReal Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef GlobalTheory.CompanionTheory.SiegelND.Coef.FibN
namespace GlobalTheory.CompanionTheory.SiegelND.Coef.FibN
theorem _root_.solution {N : ℕ} (f : SchwartzMap (Fin N → ℝ) ℂ) :
    ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖) ^ (-((N + 1 : ℕ) : ℝ)) := by
  set k : ℕ := N + 1 with hk
  refine ⟨2 ^ k * ((Finset.Iic (k, 0)).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2) f, fun y => ?_⟩
  have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) (k := k) (n := 0) le_rfl le_rfl f y
  rw [norm_iteratedFDeriv_zero] at h1
  have hy : 0 < 1 + ‖y‖ := by positivity
  rw [Real.rpow_neg hy.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith [h1, mul_comm (‖f y‖) ((1 + ‖y‖) ^ k)]
end GlobalTheory.CompanionTheory.SiegelND.Coef.FibN
