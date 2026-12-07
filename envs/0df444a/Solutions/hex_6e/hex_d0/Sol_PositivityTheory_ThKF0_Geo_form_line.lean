-- Prove2me | solution 1 for PositivityTheory.ThKF0.Geo.form_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:13:46.983724+00:00
-- url     : https://prove2.me/submissions/42bb20ab-c0d5-4651-9a31-f50212d887c5

import Definitions.hex_79.hex_7c.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_RealTest
import Definitions.hex_b3.hex_67.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_GeoAlg
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_02.hex_29.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_GeoCore
import Theorems.hex_28.hex_31.Thm_GlobalTheory_HeisSchA_rho_mem_schA
import Theorems.hex_30.hex_0d.Thm_PositivityTheory_ThKF0_Geo_lag_of_finrank
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Geo
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
namespace PositivityTheory.ThKF0.Geo
theorem _root_.solution (h : LagLine) {M : Model σ X W} {M₁ : Model σ X₁ W₁} {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ)
    {ι : Matrix (Fin n) (Fin n₁) E} {ι' : Matrix (Fin d) (Fin d₁) E} {I : Set (Matrix (Fin n) (Fin d) (AE F E))}
    (hL : HasLag M M₁ ψ ι ι' I) (l l' : Fn F n d →ₗ[ℂ] ℂ) (hl : l ∈ (adeleClass F).adm (Fin n × Fin d))
    (hl' : l' ∈ (adeleClass F).adm (Fin n × Fin d))
    (hI : ∀ u ∈ I, ∀ Φ ∈ schA F (Fin n × Fin d), l (M.co.rho ψ u Φ) = l Φ ∧ l' (M.co.rho ψ u Φ) = l' Φ)
    (hz : ∀ z : Matrix (Fin n₁) (Fin d₁) (AE F E), (M₁.co.e z).1 = 0 → ∀ Φ ∈ schA F (Fin n × Fin d),
      l (M.co.rho ψ (incM F ι * z * (incM F ι')ᵀ) Φ) = l Φ ∧ l' (M.co.rho ψ (incM F ι * z * (incM F ι')ᵀ) Φ) = l' Φ)
    (h0 : ∃ Φ ∈ schA F (Fin n × Fin d), l' Φ ≠ 0) : ∃ c : ℂ, ∀ Φ ∈ schA F (Fin n × Fin d), l Φ = c * l' Φ := by
  obtain ⟨L, h1, h2, h3⟩ := hL
  refine h F ψ hψ _ L (lag_of_finrank L h1 h2) l hl l' hl' (fun t w hw Φ hΦ => ?_) (fun t w hw Φ hΦ => ?_) h0
  · obtain ⟨u, hu, z, hz0, e⟩ := h3 t w hw
    rw [e, (hI u hu _ (GlobalTheory.HeisSchA.rho_mem_schA M ψ hψ _ Φ hΦ)).1, (hz z hz0 Φ hΦ).1]
  · obtain ⟨u, hu, z, hz0, e⟩ := h3 t w hw
    rw [e, (hI u hu _ (GlobalTheory.HeisSchA.rho_mem_schA M ψ hψ _ Φ hΦ)).2, (hz z hz0 Φ hΦ).2]
end PositivityTheory.ThKF0.Geo
