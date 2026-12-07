-- Prove2me | solution 2 for GlobalTheory.SmGL.StagesTwo.blocks_fst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:10:52.155553+00:00
-- url     : https://prove2.me/submissions/267d6925-2002-4d5e-b024-373a6c59225b

import Mathlib
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_a9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InductionInStagesTwoFactorsEquiv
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
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {a b n : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
  {β : Type} [Fintype β] [LinearOrder β] {m : β → Type} [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
theorem solution (h : a ⊕ b ≃ n) (q : parab k (two h)) (x y : a) :
    ((blocks k h q).1 : Matrix a a k) x y = (q : GL n k).val (h (.inl x)) (h (.inl y)) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
