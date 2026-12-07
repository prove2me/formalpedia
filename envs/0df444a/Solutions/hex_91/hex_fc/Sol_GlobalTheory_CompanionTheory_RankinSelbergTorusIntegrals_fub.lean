-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.fub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:22:29.021417+00:00
-- url     : https://prove2.me/submissions/a15ddece-1177-434e-8937-0d538b1794ea

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_af.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergThirdOfSecondFourth
import Theorems.hex_d4.hex_0c.Thm_GlobalTheory_CompanionTheory_RankinSelbergTorusIntegrals_integrable_G
import Theorems.hex_e0.hex_3b.Thm_GlobalTheory_CompanionTheory_RankinSelbergTorusIntegrals_mp_Rr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open Ad3 Ad3.R
open scoped ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals
theorem _root_.solution (h4 : A4) {ψ : AddChar F Circle} (hψ : IsStd ψ) {ν c : Fˣ →* ℂˣ} (hν : IsUnit1 ν) (hc : IsUnit1 c)
    {s : ℂ} (hs : Strip s) {φ₁ φ₃ : (Fin 2 → F) → ℂ} (hφ₁ : SB φ₁) (hφ₃ : SB φ₃) :
    ∫ t₁, ∫ t₃, Jf ψ ν c s φ₁ φ₃ t₁ t₃ ∂selfDualMeasure ψ ∂selfDualMeasure ψ =
      ∫ p : (Fin 2 → F) × (Fin 2 → F), φ₁ p.1 * conj (φ₃ p.2) * Kr ν c s p.1 ![0, 1] p.2 ∂((m2 ψ).prod (m2 ψ)) := by
  have hG := integrable_G h4 hψ hν hc hs hφ₁ hφ₃
  set G : (Fin 2 → F) × (Fin 2 → F) → ℂ := fun p => φ₁ p.1 * conj (φ₃ p.2) * Kr ν c s p.1 ![0, 1] p.2 with hGdef
  have hR := mp_Rr (F := F) ψ
  rw [← hR.integral_comp' G]
  have hH : Integrable (fun x => G (Rr x)) _ := (hR.integrable_comp_emb Rr.measurableEmbedding).2 hG
  rw [integral_prod _ hH]
  refine integral_congr_ae ?_
  filter_upwards [hH.prod_right_ae] with t₁ ht₁
  rw [integral_prod _ ht₁]
  rfl
end GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals
