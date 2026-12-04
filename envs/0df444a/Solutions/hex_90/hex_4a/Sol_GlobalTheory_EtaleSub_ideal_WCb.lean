-- Prove2me | solution 1 for GlobalTheory.EtaleSub.ideal_WCb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:16:15.780983+00:00
-- url     : https://prove2.me/submissions/0e8a2a6f-4936-4361-b515-502391dff4ee

import Mathlib
import Definitions.hex_94.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExactOfTieLattice
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_9a.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubOfMemSpan
import Definitions.hex_79.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FaithfullyFlatOfTie
import Theorems.hex_e3.hex_18.Thm_GlobalTheory_TiltAlgClosed_isAlgClosed_tilt_and_valuationRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.EtaleExact TensorProduct
open GlobalTheory GlobalTheory.EtaleSub
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.EtaleSub
theorem _root_.solution (I : Ideal (WCb l)) : I ≤ Ideal.span {x | x ∈ I ∧ frobW l x = x} := by
  rcases eq_or_ne I ⊥ with rfl | hI
  · exact bot_le
  haveI : PerfectRing (Cb l) l := by
    haveI := (GlobalTheory.TiltAlgClosed.isAlgClosed_tilt_and_valuationRing l).1
    infer_instance
  haveI : IsDiscreteValuationRing (WCb l) := WittVector.isDiscreteValuationRing (k := Cb l)
  obtain ⟨k, hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI
    (WittVector.irreducible l (k := Cb l))
  refine hk.le.trans (Ideal.span_mono ?_)
  rintro _ rfl
  exact ⟨hk ▸ Ideal.mem_span_singleton_self _, by rw [map_pow, map_natCast]⟩
end GlobalTheory.EtaleSub
