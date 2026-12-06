-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.StageAbs.lintegral_ofReal_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:49:23.434434+00:00
-- url     : https://prove2.me/submissions/0fb2d1e2-073e-4030-9c5f-174217fbbc9d

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_74.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationParameterContinuousStatement
import Definitions.hex_35.hex_3a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DisintegrationDensityExists
import Definitions.hex_80.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalVolumeRankOneProduct
import Definitions.hex_dd.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StagedDisintegrationComposition
import Theorems.hex_8c.hex_95.Thm_GlobalTheory_CompanionTheory_WeilSiegel_StageAbs_tsupport_slice
import Theorems.hex_b8.hex_89.Thm_GlobalTheory_CompanionTheory_WeilSiegel_StageAbs_slice_compact
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.StageAbs
open Set Filter
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (IsFibreFamily)
namespace GlobalTheory.CompanionTheory.WeilSiegel.StageAbs
theorem _root_.solution {W V X Y : Type} [TopologicalSpace W] [TopologicalSpace V]
    [MeasurableSpace V] [TopologicalSpace X] [MeasurableSpace X] {μ : Measure V} {ν : Measure X}
    {f : V → Y} {ι : X → Y} {U : Set V} {fam : X → Measure V}
    (h : IsFibreFamily μ f ι U ν univ fam) {ψ : W × V → ℝ} (hc : Continuous ψ)
    (hs : HasCompactSupport ψ) (hU : ∀ p ∈ tsupport ψ, p.2 ∈ U) (h0 : ∀ p, 0 ≤ ψ p) (w : W) (b : X) :
    ∫⁻ v, ENNReal.ofReal (ψ (w, v)) ∂(fam b) = ENNReal.ofReal (∫ v, ψ (w, v) ∂(fam b)) := by
  have hI := (h.2.2 (fun v => ψ (w, v)) (by fun_prop) (slice_compact hs w)
    (fun v hv => hU _ (tsupport_slice w hv))).1 b (mem_univ b)
  exact (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun v => h0 _)).symm
end GlobalTheory.CompanionTheory.WeilSiegel.StageAbs
