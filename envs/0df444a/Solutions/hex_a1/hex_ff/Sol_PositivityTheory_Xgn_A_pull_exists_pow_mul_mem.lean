-- Prove2me | solution 1 for PositivityTheory.Xgn.A_pull_exists.pow_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:46:10.817272+00:00
-- url     : https://prove2.me/submissions/71edb851-31ed-44bc-9eee-69d643580fd2

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_c8.hex_a8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOfFamily
import Definitions.hex_20.hex_d6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPullLine
import Definitions.hex_9e.hex_50.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_X_pull_exists
import Theorems.hex_75.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeBC_locFree_baseChange
import Theorems.hex_c8.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeBC_mem_spanOver_of_mem
import Theorems.hex_62.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeBC_smul_mem_spanOver
import Theorems.hex_59.hex_c3.Thm_PositivityTheory_Xgn_A_pull_line_map_mem
import Theorems.hex_f9.hex_f4.Thm_PositivityTheory_Xgn_A_pull_line_mseg_join


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_pull_exists
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (restrictChart)
open ReciprocityTheory.ChartRestriction.G.Geo (div_mem_chartRing)
open PositivityTheory.Xgn.A_pull_line (comb mseg_join map_mem)
open GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC (smul_mem_spanOver mem_spanOver_of_mem locFree_baseChange)
namespace PositivityTheory.Xgn.A_pull_exists
theorem _root_.solution {O Ω : Type} [CommRing O] [Field Ω] [Algebra O Ω] {K : Type} [Fintype K]
    {ι : K → Type} (x : (Σ k, ι k) → Ω) (s t : ∀ k, ι k) (hs : mseg x s ≠ 0) (a : Ω)
    (ha : a ∈ chartRing O (mseg x) s) :
    ∃ n : ℕ, (mseg x s / mseg x t) ^ n * a ∈ chartRing O (mseg x) t := by
  have hq := div_mem_chartRing (o := O) (mseg x) t s
  unfold chartRing at ha
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨u, rfl⟩ := hy
    refine ⟨1, ?_⟩
    have h : (mseg x s / mseg x t) ^ 1 * (mseg x u / mseg x s) = mseg x u / mseg x t := by
      rw [pow_one, mul_comm, div_mul_div_cancel₀ hs]
    have h2 := div_mem_chartRing (o := O) (mseg x) t u
    rw [← h] at h2
    exact h2
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add a b _ _ ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    refine ⟨m + n, ?_⟩
    have h : (mseg x s / mseg x t) ^ (m + n) * (a + b) =
        (mseg x s / mseg x t) ^ n * ((mseg x s / mseg x t) ^ m * a) +
        (mseg x s / mseg x t) ^ m * ((mseg x s / mseg x t) ^ n * b) := by ring
    rw [h]
    exact add_mem (mul_mem (pow_mem hq n) hm) (mul_mem (pow_mem hq m) hn)
  | mul a b _ _ ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    refine ⟨m + n, ?_⟩
    have h : (mseg x s / mseg x t) ^ (m + n) * (a * b) =
        ((mseg x s / mseg x t) ^ m * a) * ((mseg x s / mseg x t) ^ n * b) := by ring
    rw [h]
    exact mul_mem hm hn
end PositivityTheory.Xgn.A_pull_exists
