-- Prove2me | solution 1 for GlobalTheory.LocGL.SupportRing.isSubquotient_of_clsGL_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:14:19.541612+00:00
-- url     : https://prove2.me/submissions/3aa55d45-21dd-4eaa-9620-75ad87203827

import Mathlib
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_JHMult_jhMult_ne_zero_iff
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_6b.hex_4c.Thm_GlobalTheory_SmGL_clsGL_apply
import Theorems.hex_49.hex_52.Thm_GlobalTheory_SmGL_cls_apply_cl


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
theorem _root_.solution {N : ℕ} {B : Representation ℂ (GL (Fin N) k) W} (hB : HasFiniteLength B)
    {π : Representation ℂ (GL (Fin N) k) V} (hs : IsSmooth π) (hi : π.IsIrreducible)
    (h : clsGL B hB (IrrGL.of π hs hi) ≠ 0) : IsSubquotient π B := by
  obtain ⟨r, h1, h2⟩ := cls_apply_cl B hB ⟨V, π, hs, hi⟩
  have h3 : clsGL B hB (IrrGL.of π hs hi) = r := (clsGL_apply B hB _).trans h2
  refine jhMult_ne_zero_iff.1 fun e => h ?_
  have h5 : (r : ℕ∞) = 0 := h1.symm.trans e
  rw [h3]
  exact_mod_cast h5
end GlobalTheory.LocGL.SupportRing
