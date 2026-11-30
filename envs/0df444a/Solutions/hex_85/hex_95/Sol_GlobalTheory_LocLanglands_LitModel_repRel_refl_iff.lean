-- Prove2me | solution 1 for GlobalTheory.LocLanglands.LitModel.repRel_refl_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:15:50.603501+00:00
-- url     : https://prove2.me/submissions/7280c824-3b60-410b-9d60-893e9f6892eb

import Mathlib
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_c1.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FieldCompatibleIffWdRel
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_13.hex_26.Thm_GlobalTheory_LocLanglands_PlaceIso_refl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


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
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (x x' : IrrGL k) : RepRel (RingEquiv.refl k) x x' ↔ x = x' := by
  have hm : ∀ {n : ℕ} (g : GL (Fin n) k), GeneralLinearGroup.map (RingEquiv.refl k).toRingHom g = g :=
    fun g => Units.ext (Matrix.ext fun _ _ => rfl)
  constructor
  · rintro ⟨n, π, π', e, rfl, rfl, H⟩
    refine congrArg (Sigma.mk n) (IrrRep.cl_eq_iff.2 ⟨Representation.Equiv.mk e fun g => LinearMap.ext fun v => ?_⟩)
    have := H g v
    rw [hm] at this
    exact this
  · rintro rfl
    obtain ⟨n, c⟩ := x
    exact ⟨n, c.rep, c.rep, .refl _ _, congrArg (Sigma.mk n) c.cl_rep.symm, congrArg (Sigma.mk n) c.cl_rep.symm,
      fun g v => by rw [hm]; rfl⟩
end GlobalTheory.LocLanglands.LitModel
