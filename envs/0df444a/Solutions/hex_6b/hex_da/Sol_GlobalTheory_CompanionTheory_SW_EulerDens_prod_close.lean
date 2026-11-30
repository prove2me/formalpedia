-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.EulerDens.prod_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:52:59.145993+00:00
-- url     : https://prove2.me/submissions/3cc99ced-939e-4e8a-b946-58ed44afc514

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_54.hex_fa.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarPiRestrictedProductStatement
import Definitions.hex_a8.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarEqProductLocalMeasuresStatement
import Definitions.hex_24.hex_ff.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalGramFiberRankOneSetFormulaStatement
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_d6.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountableStatement
import Definitions.hex_91.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalProductGramFiberRankOne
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
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.EulerDens
namespace GlobalTheory.CompanionTheory.SW.EulerDens
theorem _root_.solution {ι : Type} (S : Finset ι) (a : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r : ι → ℝ, (∀ v ∈ S, |r v - a v| ≤ δ) → |∏ v ∈ S, r v - ∏ v ∈ S, a v| ≤ ε := by
  have hc : Continuous (fun r : S → ℝ => ∏ v : S, r v) :=
    continuous_finset_prod _ (fun i _ => continuous_apply i)
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hc (fun v => a v) ε hε
  refine ⟨δ / 2, half_pos hδ, fun r hr => ?_⟩
  have hd : dist (fun v : S => r v) (fun v : S => a v) < δ := by
    refine (dist_pi_lt_iff hδ).2 fun v => ?_
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hr v v.2) (half_lt_self hδ)
  have := h _ hd
  rw [Real.dist_eq, Finset.prod_coe_sort S r, Finset.prod_coe_sort S a] at this
  exact this.le
end GlobalTheory.CompanionTheory.SW.EulerDens
