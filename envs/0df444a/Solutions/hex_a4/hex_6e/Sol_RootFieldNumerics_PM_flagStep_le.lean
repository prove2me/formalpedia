-- Prove2me | solution 1 for RootFieldNumerics.PM.flagStep_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:21:18.246181+00:00
-- url     : https://prove2.me/submissions/90192532-7341-474f-8749-d68a7c7e21d4

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_3c.hex_a3.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVec
import Definitions.hex_48.hex_57.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsRightInv
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics
open NumberField Filter Topology Matrix
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
open RootFieldNumerics.PM
namespace RootFieldNumerics.PM
theorem _root_.solution {W : Type} [AddCommGroup W] [Module ℂ W] {m : ℕ} (x : Fin m → W) (U : Matrix (Fin m) (Fin m) ℂ)
    (hU : U.BlockTriangular id) (k : ℕ) : flagStep ℂ (fun j => ∑ i, U i j • x i) k ≤ flagStep ℂ x k := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨j, hj, rfl⟩
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h : j < i
  · rw [hU h, zero_smul]
    exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_, rfl⟩)
    have h1 : (i : ℕ) ≤ j := not_lt.1 h
    have h2 : (j : ℕ) < k := hj
    show (i : ℕ) < k
    omega
end RootFieldNumerics.PM
