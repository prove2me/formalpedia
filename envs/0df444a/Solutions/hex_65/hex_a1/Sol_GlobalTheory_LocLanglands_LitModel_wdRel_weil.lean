-- Prove2me | solution 1 for GlobalTheory.LocLanglands.LitModel.wdRel_weil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:12:02.103113+00:00
-- url     : https://prove2.me/submissions/96c3e4f8-bf32-4588-a3ee-63518cc53e17

import Mathlib
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_c1.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FieldCompatibleIffWdRel
import Theorems.hex_8f.hex_9e.Thm_GlobalTheory_LocLanglands_LitModel_weilRel_conj_iff
import Theorems.hex_fb.hex_f3.Thm_GlobalTheory_LocLanglands_Laws_exists_rep
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_05.hex_7c.Thm_GlobalTheory_WeilDeligne_WDRep_conj_N
import Theorems.hex_03.hex_8f.Thm_GlobalTheory_WeilDeligne_WD_exists_rep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.LitModel
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace GlobalTheory.LocLanglands.LitModel
theorem _root_.solution (τ : Weil h) (hτ : deg τ = 0) (y : WD h) :
    WDRel ((τ : G E Ω) : Ω ≃ₐ[E] Ω).toRingEquiv y y := by
  obtain ⟨n, b, rfl⟩ := y.exists_rep
  let e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofLinear (b.ρ τ⁻¹) (b.ρ τ)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
  refine ⟨n, b, b.transport e, rfl, WD.sound (b.iso_transport e).symm, ?_, fun σ σ' H => ?_⟩
  · have := b.conj_N τ⁻¹
    rw [deg_inv, hτ, neg_zero, zpow_zero, one_smul, inv_inv] at this
    exact this.symm
  · rw [(weilRel_conj_iff τ σ σ').1 H]
    show _ = b.ρ τ⁻¹ * b.ρ _ * b.ρ τ
    rw [← map_mul, ← map_mul]
    congr 1
    group
end GlobalTheory.LocLanglands.LitModel
