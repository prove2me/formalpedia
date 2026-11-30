-- Prove2me | solution 1 for GlobalTheory.LocGL.SupportRing.pos_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:31:22.854001+00:00
-- url     : https://prove2.me/submissions/38135f89-4d00-4acf-9508-0adca2f5ba0e

import Mathlib
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Theorems.hex_9a.hex_bc.Thm_GlobalTheory_LocGL_SupportRing_clsGL_nonneg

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
theorem _root_.solution {n : ℕ} (π : Representation ℂ (GL (Fin n) k) V) (h : HasFiniteLength π) :
    Pos Ψ (Ψ (clsGL π h)) := fun x => by
  rw [Ψ.symm_apply_apply]
  exact clsGL_nonneg π h x
end GlobalTheory.LocGL.SupportRing
