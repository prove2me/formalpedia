-- Prove2me | solution 1 for GlobalTheory.LocGL.SupportRing.hasSupport_speh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:11:32.960148+00:00
-- url     : https://prove2.me/submissions/27bdca01-d21e-4a69-b0ac-876dfb3a42aa

import Mathlib
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Theorems.hex_29.hex_da.Thm_GlobalTheory_LocGL_SupportRing_hasSupport_of_isSubquotient_prodIrr
import Theorems.hex_cd.hex_c2.Thm_GlobalTheory_LocGL_SupportRing_hasSupport_nu
import Theorems.hex_9e.hex_93.Thm_GlobalTheory_LocGL_IsCosocle_isSubquotient
import Theorems.hex_a1.hex_f7.Thm_GlobalTheory_LocGL_IsSocle_isSubquotient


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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.LocGL.SupportRing
theorem _root_.solution (hZ : GlobalTheory.Published.ZelevinskyPolynomialRing) {x : IrrGL k} {d N : ℕ}
    {π : Representation ℂ (GL (Fin N) k) V} (h : IsSpeh x d π) {s : Multiset (IrrGL k)} (hs : HasSupport x.rep s) :
    HasSupport π (∑ j : Fin d, s.map fun y => y.nu (((d : ℂ) - 1) / 2 - (j : ℕ))) := by
  obtain ⟨Z, Ψ, -, hΨ, -⟩ := hZ k
  obtain ⟨hd, hc⟩ := h
  exact hasSupport_of_isSubquotient_prodIrr hΨ (y := spehFactor x d)
    (t := fun j => s.map fun y => y.nu (((d : ℂ) - 1) / 2 - (j : ℕ))) (fun j => hasSupport_nu hs (((d : ℂ) - 1) / 2 - (j : ℕ))) hc.1 hc.isSubquotient
end GlobalTheory.LocGL.SupportRing
