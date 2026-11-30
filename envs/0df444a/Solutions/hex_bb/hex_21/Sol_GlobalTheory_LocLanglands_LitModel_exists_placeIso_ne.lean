-- Prove2me | solution 1 for GlobalTheory.LocLanglands.LitModel.exists_placeIso_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:12:30.128207+00:00
-- url     : https://prove2.me/submissions/84f3e082-d0d8-4b0a-8db9-948253ddd3ef

import Mathlib
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_c1.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FieldCompatibleIffWdRel
import Theorems.hex_a4.hex_ed.Thm_GlobalTheory_LocLanglands_LitModel_placeIso_weil
import Theorems.hex_06.hex_33.Thm_GlobalTheory_LocGL_IsLSeg_deg_eq
import Theorems.hex_b1.hex_0f.Thm_GlobalTheory_LocGL_IsZSeg_deg_eq
import Theorems.hex_13.hex_26.Thm_GlobalTheory_LocLanglands_PlaceIso_refl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob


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
theorem _root_.solution (h : IsPlaceOver A w) : ∃ φ : Ω ≃+* Ω, φ ≠ RingEquiv.refl Ω ∧
    PlaceIso A w A w φ (RingHom.id E) (RingEquiv.refl _) := by
  obtain ⟨φ, hφ⟩ := exists_isFrob h
  let τ : Weil h := ⟨φ, mem_Weil_of_isFrob h hφ⟩
  refine ⟨_, fun e => ?_, placeIso_weil τ⟩
  have h1 : deg τ = ((1 : ℕ) : ℤ) - (0 : ℕ) := deg_eq (actsAs_one_iff.2 hφ)
  have h2 : τ = 1 := Subtype.ext (AlgEquiv.ext fun z => DFunLike.congr_fun e z)
  rw [h2, deg_one] at h1
  omega
end GlobalTheory.LocLanglands.LitModel
