-- Prove2me | solution 1 for GlobalTheory.LagrFormLine.finrank_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:41:42.738613+00:00
-- url     : https://prove2.me/submissions/0cd60fbb-7506-4e6b-817f-c442d4e8998c

import Mathlib
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianInvariantFormsProportionalFinitePlace
import Definitions.hex_9c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagCoIsotropic
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_be.hex_5b.Thm_GlobalTheory_LagrInvForm_symp_nondeg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.LinPair
noncomputable section
open GlobalTheory GlobalTheory.LagrFormLine
open MeasureTheory ValuativeRel
namespace GlobalTheory.LagrFormLine
theorem _root_.solution {k : Type} [Field k] {κ : Type} [Fintype κ] (Λ : Submodule k ((κ → k) × (κ → k)))
    (h : ∀ a ∈ Λ, ∀ b ∈ Λ, a.1 ⬝ᵥ b.2 = b.1 ⬝ᵥ a.2) : Module.finrank k Λ ≤ Fintype.card κ := by
  have hle : Λ ≤ (GlobalTheory.LagrInvForm.symp k κ).orthogonal Λ := fun b hb a ha => sub_eq_zero.2 (h a ha b hb)
  have hr := LinearMap.BilinForm.finrank_orthogonal (GlobalTheory.LagrInvForm.symp_nondeg k κ) Λ
  have h3 := Submodule.finrank_mono hle
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at hr
  omega
end GlobalTheory.LagrFormLine
