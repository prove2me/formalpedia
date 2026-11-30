-- Prove2me | solution 1 for GlobalTheory.LocGL.SupportRing.eq_sum_bas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:15:36.712132+00:00
-- url     : https://prove2.me/submissions/4fa7ef05-c137-47aa-8b66-393442c8b2b7

import Mathlib
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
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
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.SupportRing
open GlobalTheory.SmGL.MultiIrr GlobalTheory.JHMult
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {A : Type 1} [CommRing A]
variable {Ψ : GrothGL k ≃+ A}
namespace GlobalTheory.LocGL.SupportRing
theorem _root_.solution (a : A) : a = ∑ x ∈ (Ψ.symm a).support, (Ψ.symm a x) • bas Ψ x := by
  conv_lhs => rw [← Ψ.apply_symm_apply a, ← Finsupp.sum_single (Ψ.symm a)]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [bas, ← map_zsmul, Finsupp.smul_single_one]
end GlobalTheory.LocGL.SupportRing
