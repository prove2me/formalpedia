-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CPts.val_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:53:10.929661+00:00
-- url     : https://prove2.me/submissions/39c4676d-2a19-4ce2-b67b-d1ab5492c033

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_76.hex_f8.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_FiniteEtaleSurjectiveOfPullback
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2c.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartNormPtsA
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_5a.hex_63.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorSumIdentityBaseChangeStatement
import Definitions.hex_79.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagValuationNormalizationStatement
import Definitions.hex_4f.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ValuationRingExtensionSpecializationStatement
import Definitions.hex_fc.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_StepRowsInverseNonzeroEntryStatement
import Definitions.hex_1b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenericFlagAlgebraicallyIndependentStatement
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Theorems.hex_f2.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_isMultiHomog_rename_block
import Theorems.hex_93.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_aeval_comp_ringHom
import Theorems.hex_04.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_eval_rename_block
import Theorems.hex_c2.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_rename_notMem
import Theorems.hex_d4.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_blockMap_base
import Theorems.hex_73.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_base_mem
import Theorems.hex_64.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_PB_ValRing_aeval_ne_zero_of_notMem
import Theorems.hex_52.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_PB_ValRing_eval_ne_zero_of_notMem
import Theorems.hex_3f.hex_44.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_valAt_eq_31bc992f98c6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CPts
open GlobalTheory.CompanionTheory.Ar.PB.ValRing
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} (M : FlagModel y Ψ N j)
namespace GlobalTheory.CompanionTheory.Ar.PB.CPts
theorem _root_.solution {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal y)) {s : M.Ω}
    (hs : RegAt M.x (mCoordIdeal (basePart M.blk z)) s) :
    IsValueAt y (algebraMap M.Ω Φ s) z (valAt M.x s (basePart M.blk z)) := by
  have hb := blockMap_base M
  have hzb := base_mem M hz
  obtain ⟨d, g, h, hg, hh, hn, heq⟩ := hs
  have hg' := isMultiHomog_rename_block hb hg
  have hh' := isMultiHomog_rename_block hb hh
  have hn' : rename _ h ∉ mCoordIdeal z := rename_notMem hb hn
  have hy : y ∘ (fun q : Σ k, baseIdx ι M.blk k => (⟨q.1.1, q.2⟩ : Σ k, ι k)) = (algebraMap M.Ω Φ) ∘ M.x :=
    funext M.y_base
  have heq' : aeval y (rename (fun q : Σ k, baseIdx ι M.blk k => (⟨q.1.1, q.2⟩ : Σ k, ι k)) g) =
      algebraMap M.Ω Φ s * aeval y (rename (fun q : Σ k, baseIdx ι M.blk k => (⟨q.1.1, q.2⟩ : Σ k, ι k)) h) := by
    rw [aeval_rename, aeval_rename, hy, aeval_comp_ringHom, aeval_comp_ringHom, heq, map_mul]
  have v1 : IsValueAt M.x s (basePart M.blk z) _ :=
    ⟨d, g, h, hg, hh, aeval_ne_zero_of_notMem hzb hh hn, heq, eval_ne_zero_of_notMem hh hn, rfl⟩
  have v2 : IsValueAt y (algebraMap M.Ω Φ s) z _ :=
    ⟨_, _, _, hg', hh', aeval_ne_zero_of_notMem hz hh' hn', heq', eval_ne_zero_of_notMem hh' hn', rfl⟩
  rw [valAt_eq hzb v1, eval_rename_block, eval_rename_block] at *
  exact v2
end GlobalTheory.CompanionTheory.Ar.PB.CPts
