-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSZeta.lintegral_lowS_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:48:09.715519+00:00
-- url     : https://prove2.me/submissions/8c76c6cb-2402-4c44-9071-826ae2749f5b

import Mathlib
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
import Definitions.hex_9d.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnLowerZetaIntegrand
import Theorems.hex_40.hex_80.Thm_GlobalTheory_CompanionTheory_RSZeta_linv_lowW
import Theorems.hex_a2.hex_86.Thm_GlobalTheory_CompanionTheory_RSZeta_measurable_lowS
import Theorems.hex_9c.hex_0a.Thm_GlobalTheory_CompanionTheory_RSZeta_lowS_dg
import Theorems.hex_f9.hex_86.Thm_GlobalTheory_CompanionTheory_RSZeta_linv_ind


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
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSZeta
namespace GlobalTheory.CompanionTheory.RSZeta
theorem _root_.solution {μ : Measure G2} {𝓕 : Set G2} {mK : Measure KA} {𝓓 : Set Jd} {H : G2 → ℂ}
    (hG : Ad3.R.G1a) (h0 : Set0 μ 𝓕 mK 𝓓) (hH : Aut H) (σ : ℝ) {z : Jd} (hz : md z ^ 2 = 1 / 2) (n : ℕ) :
    ∫⁻ g in 𝓕, lowS H σ (n + 1) g ∂μ = ENNReal.ofReal ((1 / 2 : ℝ) ^ σ) * ∫⁻ g in 𝓕, lowS H σ n g ∂μ := by
  have hT := ((hG μ 𝓕 mK 𝓓 h0).2.2 (fun g => dg2 z z * g) (Or.inr (Or.inr ⟨z, rfl⟩))).1 (lowS H σ (n + 1))
    (measurable_lowS hH σ (n + 1)) (linv_ind (linv_lowW hH σ) (dyShell (n + 1)))
  rw [← hT, ← lintegral_const_mul _ (measurable_lowS hH σ n)]
  exact lintegral_congr fun g => lowS_dg hH σ hz n g
end GlobalTheory.CompanionTheory.RSZeta
