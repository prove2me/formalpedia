-- Prove2me | solution 1 for GlobalTheory.LocLanglands.LitModel.weilRel_conj_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:03:18.100519+00:00
-- url     : https://prove2.me/submissions/00003662-ebc5-4b3e-b163-48622f74d445

import Mathlib
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_c1.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FieldCompatibleIffWdRel
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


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
theorem _root_.solution (τ σ σ' : Weil h) :
    WeilRel ((τ : G E Ω) : Ω ≃ₐ[E] Ω).toRingEquiv σ σ' ↔ σ' = τ * σ * τ⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, eq_comm]
  exact ⟨fun H => Subtype.ext (AlgEquiv.ext H), fun H z => DFunLike.congr_fun (congrArg Subtype.val H) z⟩
end GlobalTheory.LocLanglands.LitModel
