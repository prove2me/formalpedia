-- Prove2me | solution 1 for GlobalTheory.LocGL.SupportRing.clsGL_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:17:11.580355+00:00
-- url     : https://prove2.me/submissions/ce28bce8-691f-446f-8d5d-d225011cf8f3

import Mathlib
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_15.hex_f4.Thm_GlobalTheory_SmGL_clsGL_irr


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
namespace GlobalTheory.LocGL.SupportRing
theorem _root_.solution (x : IrrGL k) (h : HasFiniteLength x.rep) : clsGL x.rep h = Finsupp.single x 1 := by
  obtain ⟨n, c⟩ := x
  exact (clsGL_irr c.rep h).trans (by rw [IrrCl.cl_rep])
end GlobalTheory.LocGL.SupportRing
