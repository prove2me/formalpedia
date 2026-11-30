-- Prove2me | solution 1 for GlobalTheory.AbCoh.exists_wedge_hyp_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:37:23.038173+00:00
-- url     : https://prove2.me/submissions/b0e3f69e-b3b7-4d01-8231-134481cecb59

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_0a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalOneFormFrameCoordinatesConstantStatement
import Definitions.hex_77.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCupOneFormsZeroImpCoordinatesZeroStatement
import Definitions.hex_76.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupSumClosedGlobalOneFormsEqZeroIffSumWedgeStatement
import Definitions.hex_be.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperH2GeneratedByCupsStatement
import Definitions.hex_d7.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWedgeGlobalOneFormsEqZeroIffStatement
import Definitions.hex_52.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorSquareKerOfSurjectiveStatement
import Definitions.hex_7b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperH2ExteriorSquareIso
import Theorems.hex_9e.hex_66.Thm_P2M_GlobalTheory_AbCoh__Two_apply_63110fbf2b67
import Theorems.hex_98.hex_30.Thm_P2M_GlobalTheory_AbCoh_sum_sum__Two_of_symm_2966c7908e33
import Theorems.hex_16.hex_27.Thm_GlobalTheory_AbCoh_hypercohomologyTwo_cup_forget_forms
import Theorems.hex_4e.hex_2c.Thm_P2M_GlobalTheory_AbCoh_cupWedge__Two_1a44d08a1dcd
import Theorems.hex_61.hex_66.Thm_GlobalTheory_AbCoh_exact_clAll_toO
import Theorems.hex_f6.hex_3d.Thm_GlobalTheory_CechDR_IsPull1_toO
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_9e.hex_52.Thm_GlobalTheory_T_cupSum_closedGlobalOneForms_eq_zero_iff_sumWedge
import Theorems.hex_25.hex_32.Thm_GlobalTheory_T_globalOneFormFrame_coordinates_constant
import Theorems.hex_b4.hex_95.Thm_GlobalTheory_T_hyper_h2_generated_by_cups
import Theorems.hex_d2.hex_ad.Thm_GlobalTheory_T_sumWedgeGlobalOneForms_eq_zero_iff
import Theorems.hex_4a.hex_3d.Thm_GlobalTheory_T_sum_cup_oneForms_zero_imp_coordinates_zero
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_c4.hex_1d.Thm_P2M_GlobalTheory_T_exists_sum__Multi_of_exteriorSquare_map_eq_zero_14320df09dfd
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbCoh
namespace GlobalTheory.AbCoh
theorem _root_.solution : ∀ (R : Type) [CommRing R] (C : Type) [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R),
    HasFrame F → CohomZeroIsConstants F → Closed1 F = ⊤ → Function.Surjective (toO F) → WedgeO F →
    (∀ a, cupHyp F a a = 0) → ∃ e : ⋀[R]^2 (Hyp1 F) ≃ₗ[R] Hyp2 F,
      ∀ a b, e (exteriorPower.ιMulti R 2 ![a, b]) = cupHyp F a b := by
  intro R _ C _ F hF h0 hc hs hw halt
  let e₀ := cupWedge F halt
  have e₀_ι : ∀ a b, e₀ (ιTwo a b) = cupHyp F a b := cupWedge_ιTwo F halt
  have hsurj : Function.Surjective e₀ := by
    intro z
    obtain ⟨n, a, b, rfl⟩ := GlobalTheory.T.hyper_h2_generated_by_cups R C F hF h0 hc hs hw z
    exact ⟨∑ k, ιTwo (a k) (b k), by simp only [map_sum, e₀_ι]⟩
  have hex := exact_clAll_toO F hc
  have hinj : Function.Injective e₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    obtain ⟨ew, hew⟩ := hw

    have hcomm : ew.toLinearMap ∘ₗ exteriorPower.map 2 (toO F) = hypercohomologyTwoToAlgebraCohomology F ∘ₗ e₀ := by
      refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
      have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
      have hv' : (toO F) ∘ v = ![toO F (v 0), toO F (v 1)] := by funext i; fin_cases i <;> rfl
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_coe, exteriorPower.map_apply_ιMulti, hv', hew]
      rw [hv, ← ιTwo_apply, e₀_ι, hypercohomologyTwo_cup_forget_forms]
      rfl
    have h1 : exteriorPower.map 2 (toO F) t = 0 := by
      apply ew.injective
      have := LinearMap.congr_fun hcomm t
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at this
      rw [this, ht, map_zero, map_zero]
    obtain ⟨m, a, w, rfl⟩ := GlobalTheory.T.exists_sum_ιMulti_of_exteriorSquare_map_eq_zero R (Glob1 F) (Hyp1 F) (CatCoh.H1 F) (clAll F hc) (toO F) hs hex t h1
    simp only [← ιTwo_apply] at ht ⊢
    have hsum : ∑ k, cupHyp F (a k) (clAll F hc (w k)) = 0 := by
      simpa only [map_sum, e₀_ι] using ht
    obtain ⟨N, ⟨Φ⟩⟩ := hF
    obtain ⟨l, -, hl⟩ := GlobalTheory.T.globalOneFormFrame_coordinates_constant R C F h0 N Φ
    let x : Fin N → Hyp1 F := fun i ↦ clAll F hc (Φ.w i)
    have hcl : ∀ v : Glob1 F, clAll F hc v = ∑ i, l i v • x i := by
      intro v
      conv_lhs => rw [hl v]
      simp only [map_sum, map_smul, x]

    let Mi : Fin N → Hyp1 F := fun i ↦ ∑ k, l i (w k) • a k
    have ht1 : ∑ k, ιTwo (R := R) (a k) (clAll F hc (w k)) = ∑ i, ιTwo (Mi i) (x i) := by
      simp only [hcl, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Mi]
      exact Finset.sum_comm
    have hM0 : ∀ i, toO F (Mi i) = 0 := by
      intro i
      have := GlobalTheory.T.sum_cup_oneForms_zero_imp_coordinates_zero R C F ⟨N, ⟨Φ⟩⟩ h0 hc hs m a w hsum (l i)
      simpa only [Mi, map_sum, map_smul] using this
    have hMu : ∀ i, ∃ u, clAll F hc u = Mi i := fun i ↦ (hex (Mi i)).1 (hM0 i)
    choose u hu using hMu
    rw [ht1]
    simp only [← hu]
    have hcup : ∑ i, cupHyp F (clAll F hc (u i)) (clAll F hc (Φ.w i)) = 0 := by
      rw [← ht, ht1]
      simp only [← hu, map_sum, e₀_ι, x]
    have hw2 := (GlobalTheory.T.cupSum_closedGlobalOneForms_eq_zero_iff_sumWedge R C F hc hs N u Φ.w).1 hcup
    have hsym := (GlobalTheory.T.sumWedgeGlobalOneForms_eq_zero_iff R C F ⟨N, ⟨Φ⟩⟩ h0 N u Φ.w).1 hw2
    let c : Fin N → Fin N → R := fun p q ↦ ∑ i, l p (u i) * l q (Φ.w i)
    have hc' : ∀ p q, c p q = c q p := by
      intro p q
      have := hsym (l p) (l q)
      rw [Finset.sum_sub_distrib, sub_eq_zero] at this
      simp only [c]
      rw [this]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have step : ∀ i, ιTwo (R := R) (clAll F hc (u i)) (x i) =
        ∑ p, ∑ q, (l p (u i) * l q (Φ.w i)) • ιTwo (R := R) (x p) (x q) := by
      intro i
      rw [hcl (u i)]
      conv_lhs => rw [show x i = ∑ q, l q (Φ.w i) • x q from hcl (Φ.w i)]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [mul_comm]
    have hexp : ∑ i, ιTwo (R := R) (clAll F hc (u i)) (x i) = ∑ p, ∑ q, c p q • ιTwo (R := R) (x p) (x q) := by
      simp only [step]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [c, Finset.sum_smul]
    rw [hexp]
    exact sum_sum_ιTwo_of_symm x c hc'
  refine ⟨LinearEquiv.ofBijective e₀ ⟨hinj, hsurj⟩, fun a b ↦ ?_⟩
  have := e₀_ι a b
  rw [ιTwo_apply] at this
  exact this
end GlobalTheory.AbCoh
