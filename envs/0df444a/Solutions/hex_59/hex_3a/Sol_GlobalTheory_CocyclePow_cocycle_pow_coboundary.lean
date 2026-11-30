-- Prove2me | solution 1 for GlobalTheory.CocyclePow.cocycle_pow_coboundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:39:05.08962+00:00
-- url     : https://prove2.me/submissions/94012048-2841-4dce-8875-67edab48c6a6

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_50.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeBiadditiveSymmAdjointIntegralEnd
import Definitions.hex_da.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PderivCoeffOptionEquivLeft
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Definitions.hex_68.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupCocycleLthPowerCoboundaryModMaximal
import Theorems.hex_8c.hex_d1.Thm_GlobalTheory_CocyclePow_exp_low
import Theorems.hex_50.hex_10.Thm_GlobalTheory_CocyclePow_v_nat
import Theorems.hex_bc.hex_b4.Thm_GlobalTheory_CocyclePow_coeff_option_exp
import Theorems.hex_f3.hex_ed.Thm_GlobalTheory_CocyclePow_hCoef_zero
import Theorems.hex_86.hex_59.Thm_GlobalTheory_CocyclePow_cob_smul
import Theorems.hex_f0.hex_6c.Thm_GlobalTheory_CocyclePow_exists_series
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_05.hex_36.Thm_GlobalTheory_GaugeCocycle_intS_iff_ig
import Theorems.hex_fb.hex_e0.Thm_GlobalTheory_PlaceProj_ge_of_unit_mul
import Theorems.hex_b3.hex_c3.Thm_GlobalTheory_PlaceProj_mm_l_mul
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.RowVal GlobalTheory.RowVal.EndCalc ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab
open GlobalTheory GlobalTheory.CocyclePow
open MvPowerSeries
variable {C : Type} [Field C]
variable {V : VF C} {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ] {X : RawChart C d I κ}
namespace GlobalTheory.CocyclePow
theorem _root_.solution : ∀ (C : Type) [Field C] (V : VF C) (d : ℕ) [NeZero d] (I : Fin 2 → Type) [∀ g, Fintype (I g)] (κ : Type) [Fintype κ] (X : RawChart C d I κ), RLaw X V → ∀ γ : κ → PowerSeries C, IsCv V γ → (∀ i n, 2 ≤ n → n < V.l ^ 2 → PowerSeries.coeff n (alongCv γ (X.lg i)) = 0) → IntS V (c2 X fun i => PowerSeries.coeff 1 (γ i)) ∧ ∀ μ, V.MM (MvPowerSeries.coeff μ ((c2 X fun i => PowerSeries.coeff 1 (γ i)) ^ V.l + cob X ((V.l : C) • hCoef X γ V.l))) := by
  intro C _ V d _ I _ κ _ X H γ hγ _
  haveI := H.charZero
  obtain ⟨F, hc, hF, he, h1⟩ := exists_series H hγ
  have h0 : PowerSeries.constantCoeff (optionEquivLeft _ C F) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, he, hCoef_zero H fun i => (hγ i).1,
      ← zero_smul C (0 : MvPowerSeries κ C), cob_smul H, zero_smul, neg_zero]
  obtain ⟨a, s, hs, e⟩ := exp_low (C := C) (Ig (GaugeCocycle.valRing V) C (Fin 2 × κ)) V.l_prime (by
    intro u hu x hx
    rw [← GaugeCocycle.intS_iff_ig] at hx ⊢
    intro μ
    have hu0 : (u : C) ≠ 0 := by
      rw [Nat.cast_ne_zero]; rintro rfl; exact hu (dvd_zero _)
    refine PlaceProj.ge_of_unit_mul (v_nat V hu) ?_
    rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ hu0]
    exact hx μ) _ h0 (by
    intro n
    rw [← coeff_option_exp hc h0, ← GaugeCocycle.intS_iff_ig]
    intro μ
    rw [coeff_coeff_optionEquivLeft]
    exact hF _)
  rw [h1] at a e
  rw [he, smul_neg, sub_neg_eq_add, ← cob_smul H] at e
  refine ⟨(GaugeCocycle.intS_iff_ig V _).2 a, fun μ => ?_⟩
  rw [e, map_smul, smul_eq_mul]
  exact PlaceProj.mm_l_mul ((GaugeCocycle.intS_iff_ig V _).2 hs μ)
end GlobalTheory.CocyclePow
