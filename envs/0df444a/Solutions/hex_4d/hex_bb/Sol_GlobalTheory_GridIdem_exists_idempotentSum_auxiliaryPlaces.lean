-- Prove2me | solution 1 for GlobalTheory.GridIdem.exists_idempotentSum_auxiliaryPlaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:31:23.176455+00:00
-- url     : https://prove2.me/submissions/2f70bd88-a141-452a-81e9-a43b84f3fe01

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Theorems.hex_f9.hex_26.Thm_GlobalTheory_GridIdem_exists_isIdemSum
import Theorems.hex_38.hex_e4.Thm_GlobalTheory_ChiGrid_Places_under_w


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links GlobalTheory.ChiGrid
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridIdem
open GlobalTheory.IdemModTwo
variable {D : D7}
namespace GlobalTheory.GridIdem
theorem _root_.solution : ∀ (D : D7) (T : Type) (L : LevCh D T) (P : Places L), ∃ e : Formalism.L2.Theta.AE D, IsIdemSum e P.W0 := by
  classical
  intro D T L P
  have hm : ∀ Q ∈ P.W0, ∃ v ∈ P.S0, P.w v = Q := fun Q hQ => by
    unfold Places.W0 at hQ
    exact Finset.mem_image.1 (by convert hQ)
  refine exists_isIdemSum _ (fun Q hQ => ?_) fun Q hQ Q' hQ' h => ?_
  · obtain ⟨v, hv, rfl⟩ := hm Q hQ
    exact P.w_split v hv
  · obtain ⟨v, hv, rfl⟩ := hm Q hQ
    obtain ⟨v', hv', rfl⟩ := hm Q' hQ'
    rw [P.under_w hv, P.under_w hv'] at h
    rw [h]
end GlobalTheory.GridIdem
