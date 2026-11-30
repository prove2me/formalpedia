-- Prove2me | solution 1 for GlobalTheory.SW.DiagSplit.exists_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:25:43.555129+00:00
-- url     : https://prove2.me/submissions/ba8cbdd9-b4a3-4a36-80e3-40eb57c8513d

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_d1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledLatticeSplit
import Theorems.hex_2c.hex_c9.Thm_GlobalTheory_SW_DiagSplit_exists_matrix
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DiagSplit
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
namespace GlobalTheory.SW.DiagSplit
theorem _root_.solution (L₁ L₂ : Lt E r) (h₁ : L₁.FG) (h₂ : L₂.FG) :
    ∃ A : Matrix (Fin r) (Fin r) E, ∀ d ∈ L₁ ⊔ L₂, d ᵥ* A ∈ L₁ ∧ d ᵥ* A - d ∈ L₂ := by
  classical
  have hP : (L₁ ⊔ L₂).FG := Submodule.FG.sup h₁ h₂
  have : Module.Finite (𝓞 E) (L₁ ⊔ L₂ : Lt E r) := Module.Finite.iff_fg.mpr hP
  have : Module.FinitePresentation (𝓞 E) (L₁ ⊔ L₂ : Lt E r) := Module.finitePresentation_of_finite _ _
  have : Module.Projective (𝓞 E) (L₁ ⊔ L₂ : Lt E r) := Module.Flat.projective_of_finitePresentation
  let f : L₁ →ₗ[𝓞 E] (Fin r → E) ⧸ L₂ := L₂.mkQ ∘ₗ L₁.subtype
  let g : (L₁ ⊔ L₂ : Lt E r) →ₗ[𝓞 E] LinearMap.range f :=
    LinearMap.codRestrict (LinearMap.range f) (L₂.mkQ ∘ₗ (L₁ ⊔ L₂).subtype) (by
      intro d
      obtain ⟨y₁, hy₁, y₂, hy₂, hd⟩ := Submodule.mem_sup.mp d.2
      refine ⟨⟨y₁, hy₁⟩, ?_⟩
      simp only [f, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply]
      rw [Submodule.Quotient.eq, ← hd]
      simpa using L₂.neg_mem hy₂)
  obtain ⟨h, hh⟩ := Module.projective_lifting_property f.rangeRestrict g
    (LinearMap.surjective_rangeRestrict f)
  obtain ⟨A, hA⟩ := exists_matrix (R := 𝓞 E) (K := E) (L₁ ⊔ L₂) (L₁.subtype ∘ₗ h)
  refine ⟨A, fun d hd => ?_⟩
  have e1 := hA ⟨d, hd⟩
  have e2 := congrArg Subtype.val (LinearMap.congr_fun hh ⟨d, hd⟩)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at e1
  simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, LinearMap.rangeRestrict,
    f, Submodule.subtype_apply, Submodule.mkQ_apply, g] at e2
  rw [e1]
  exact ⟨(h ⟨d, hd⟩).2, (Submodule.Quotient.eq L₂).mp e2⟩
end GlobalTheory.SW.DiagSplit
