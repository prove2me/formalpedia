-- Prove2me | solution 1 for GlobalTheory.SmGL.StagesTwo.deltaHalf_lex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:56:00.986625+00:00
-- url     : https://prove2.me/submissions/390f62c5-38f0-4f2a-8819-8b540db184e1

import Mathlib
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_a9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InductionInStagesTwoFactorsEquiv
import Theorems.hex_fb.hex_5e.Thm_GlobalTheory_SmGL_StagesTwo_prod_lex
import Theorems.hex_e6.hex_2b.Thm_GlobalTheory_SmGL_StagesTwo_modExp_inl
import Theorems.hex_dc.hex_7b.Thm_GlobalTheory_SmGL_StagesTwo_modExp_inr
import Theorems.hex_f7.hex_58.Thm_GlobalTheory_SmGL_absPow_add
import Theorems.hex_44.hex_e2.Thm_GlobalTheory_SmGL_deltaHalf_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.StagesTwo
open GlobalTheory.SmGL.MultiIrr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {β₀ β₁ : Type} [Fintype β₀] [LinearOrder β₀] [Fintype β₁] [LinearOrder β₁]
  {m : β₀ ⊕ₗ β₁ → Type} [∀ c, Fintype (m c)] [∀ c, DecidableEq (m c)]
  {a b n V W U : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
namespace GlobalTheory.SmGL.StagesTwo
theorem _root_.solution (g : Levi k m) :
    deltaHalf k m g = absPow k ((Fintype.card (Σ j, m (toLex (Sum.inr j))) : ℂ) / 2)
        (∏ i, GeneralLinearGroup.det (g (toLex (Sum.inl i)))) *
      absPow k (-(Fintype.card (Σ i, m (toLex (Sum.inl i))) : ℂ) / 2)
        (∏ j, GeneralLinearGroup.det (g (toLex (Sum.inr j)))) *
      deltaHalf k (fun i => m (toLex (Sum.inl i))) (fun i => g (toLex (Sum.inl i))) *
      deltaHalf k (fun j => m (toLex (Sum.inr j))) (fun j => g (toLex (Sum.inr j))) := by
  have A : ∀ i, absPow k ((modExp m (toLex (Sum.inl i)) : ℂ) / 2) (GeneralLinearGroup.det (g (toLex (Sum.inl i)))) =
      absPow k ((modExp (fun i => m (toLex (Sum.inl i))) i : ℂ) / 2) (GeneralLinearGroup.det (g (toLex (Sum.inl i)))) *
      absPow k ((Fintype.card (Σ j, m (toLex (Sum.inr j))) : ℂ) / 2) (GeneralLinearGroup.det (g (toLex (Sum.inl i)))) := by
    intro i
    rw [modExp_inl, ← MonoidHom.mul_apply, ← absPow_add]
    congr 2
    push_cast
    ring
  have B : ∀ j, absPow k ((modExp m (toLex (Sum.inr j)) : ℂ) / 2) (GeneralLinearGroup.det (g (toLex (Sum.inr j)))) =
      absPow k ((modExp (fun j => m (toLex (Sum.inr j))) j : ℂ) / 2) (GeneralLinearGroup.det (g (toLex (Sum.inr j)))) *
      absPow k (-(Fintype.card (Σ i, m (toLex (Sum.inl i))) : ℂ) / 2) (GeneralLinearGroup.det (g (toLex (Sum.inr j)))) := by
    intro j
    rw [modExp_inr, ← MonoidHom.mul_apply, ← absPow_add]
    congr 2
    push_cast
    ring
  rw [deltaHalf_apply, deltaHalf_apply, deltaHalf_apply, prod_lex, Finset.prod_congr rfl fun i _ => A i,
    Finset.prod_congr rfl fun j _ => B j, Finset.prod_mul_distrib, Finset.prod_mul_distrib, map_prod, map_prod]
  ac_rfl
end GlobalTheory.SmGL.StagesTwo
