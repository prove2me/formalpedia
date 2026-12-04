-- Prove2me | solution 1 for Formalism.L2.KerInert.PullbackComparison.exists_perm_of_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:34:04.50733+00:00
-- url     : https://prove2.me/submissions/baee35c5-13da-4a23-bafe-cacec890e29b

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_23.hex_78.Thm_Formalism_L2_Th1_F_EvenThetaIsogeny_count
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MvPolynomial Classical
variable (D : D7) {N N' : ℕ}
namespace Formalism.L2.KerInert.PullbackComparison
theorem _root_.solution {β : Type*} {m : ℕ} (g g' : Fin m → β)
    (h : Multiset.map g Finset.univ.val = Multiset.map g' Finset.univ.val) :
    ∃ σ : Equiv.Perm (Fin m), ∀ j, g (σ j) = g' j := by
  have h1 : ∀ (f : Fin m → β) (b : β),
      Fintype.card {j // f j = b} = Multiset.count b (Multiset.map f Finset.univ.val) := by
    intro f b
    rw [Multiset.count_map, Fintype.card_subtype, Finset.card_def, Finset.filter_val]
    congr 1
    apply Multiset.filter_congr
    intro x _
    exact eq_comm
  have hc : ∀ b, Fintype.card {j // g' j = b} = Fintype.card {j // g j = b} := by
    intro b; rw [h1, h1, h]
  let e : ∀ b, {j // g' j = b} ≃ {j // g j = b} := fun b => Fintype.equivOfCardEq (hc b)
  refine ⟨(Equiv.sigmaFiberEquiv g').symm.trans ((Equiv.sigmaCongrRight e).trans
    (Equiv.sigmaFiberEquiv g)), fun j => ?_⟩
  exact (e (g' j) ⟨j, rfl⟩).2
end Formalism.L2.KerInert.PullbackComparison
