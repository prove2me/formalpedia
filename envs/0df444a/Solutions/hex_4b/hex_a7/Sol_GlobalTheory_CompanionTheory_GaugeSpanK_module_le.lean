-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GaugeSpanK.module_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:06:23.055646+00:00
-- url     : https://prove2.me/submissions/150f6bb7-8e63-401d-b923-c48b0cc81e00

import Mathlib
import Definitions.hex_85.hex_7a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteGlobalStability_GenStable
import Definitions.hex_66.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaugeSmul
import Theorems.hex_f9.hex_d8.Thm_GlobalTheory_CompanionTheory_GaugeSpanK_finiteModule_le_bnd
import Theorems.hex_ff.hex_cc.Thm_GlobalTheory_CompanionTheory_GaugeSpanK_bnd_bdd
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaugeSpanK
open Ad3 Ad3.K Ad3.K.GPK
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.GaugeSpanK
theorem _root_.solution (Ω : Set (FiniteAdeleRing (𝓞 K) K)) (hΩ : IsCompact Ω) :
    ∃ B : ℝ, 0 < B ∧ ∀ a : IdeleGroup K, (a : 𝔸[K]).2 ∈ Ω →
      (IdeleGroup.ideleModule K a : ℝ) ≤ B * ∏ w : InfinitePlace K, (1 + ‖(a : 𝔸[K]).1 w‖) ^ w.mult := by
  obtain ⟨B, hB, h⟩ := bnd_bdd Ω hΩ
  refine ⟨B, hB, fun a ha => ?_⟩
  rw [IdeleGroup.ideleModule_apply, mul_comm]
  have h1 := (finiteModule_le_bnd a).trans (h _ ha)
  have h2 : IdeleGroup.infiniteModule a ≤ ∏ w : InfinitePlace K, (1 + ‖(a : 𝔸[K]).1 w‖) ^ w.mult := by
    refine Finset.prod_le_prod (fun w _ => by positivity) fun w _ => ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
  exact mul_le_mul h1 h2 (IdeleGroup.infiniteModule_pos a).le hB.le
end GlobalTheory.CompanionTheory.GaugeSpanK
