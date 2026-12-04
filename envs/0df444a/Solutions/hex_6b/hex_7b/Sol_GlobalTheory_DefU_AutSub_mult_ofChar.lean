-- Prove2me | solution 1 for GlobalTheory.DefU.AutSub.mult_ofChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:50.477055+00:00
-- url     : https://prove2.me/submissions/49bb8066-bf71-4d52-a60a-52af013c4f47

import Mathlib
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Theorems.hex_dc.hex_c9.Thm_GlobalTheory_DefU_AutSub_incl_ne_zero
import Theorems.hex_46.hex_32.Thm_GlobalTheory_DefU_AutSub_rep_ofChar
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
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.DefU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.DefU
namespace AutSub
theorem _root_.solution (χ : Formalism.L2.Host.HChar E) : (AutSub.ofChar n χ).mult = 1 := by
  refine (finrank_eq_one_iff_of_nonzero' _ (AutSub.ofChar n χ).incl_ne_zero).2 fun f => ?_
  let e : (AutSub.ofChar n χ).V := ⟨detFn n χ, Submodule.mem_span_singleton_self _⟩
  have h1 : (f e).1 = (f e).1 1 • detFn n χ := funext fun g => by
    have h := congrFun (congrArg Subtype.val (f.isIntertwining _ _ g e)) 1
    rw [AutSub.rep_ofChar, map_smul] at h
    have h' : detFn n χ g * (f e).1 1 = (f e).1 (1 * g) := h
    rw [one_mul] at h'
    rw [← h', mul_comm]
    rfl
  refine ⟨(f e).1 1, DFunLike.ext _ _ fun φ => ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 φ.2
  obtain rfl : c • e = φ := Subtype.ext hc
  rw [map_smul, map_smul]
  exact congrArg _ (Subtype.ext h1.symm)
end AutSub
end GlobalTheory.DefU
