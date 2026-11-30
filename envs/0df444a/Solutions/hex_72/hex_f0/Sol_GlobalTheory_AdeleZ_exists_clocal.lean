-- Prove2me | solution 1 for GlobalTheory.AdeleZ.exists_clocal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:47:08.188944+00:00
-- url     : https://prove2.me/submissions/96314516-0f60-403f-aedf-e93d29acecdb

import Mathlib
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Definitions.hex_f8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousFiniteAdeleEquivRatInt
import Theorems.hex_d5.hex_11.Thm_GlobalTheory_AdeleZ_padic_ccast
import Theorems.hex_8b.hex_40.Thm_GlobalTheory_NormLevelCompare_cj_tr
import Theorems.hex_23.hex_63.Thm_GlobalTheory_NormLevelCompare_padicEquiv_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.NormLevelCompare.cj_tr



set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.AdeleZ
open Rat.HeightOneSpectrum GlobalTheory.NormLevelCompare
attribute [local instance] GlobalTheory.AdeleZ._p2m_local_instance_6ac84f3d66_12
namespace GlobalTheory.AdeleZ
theorem _root_.solution (w : HeightOneSpectrum ℤ) :
    ∃ e : (primeCorr w).adicCompletion ℚ ≃A[ℚ] w.adicCompletion ℚ,
      ∀ x, e x ∈ w.adicCompletionIntegers ℚ ↔ x ∈ (primeCorr w).adicCompletionIntegers ℚ := by
  have h : primesEquiv (primeCorr w) = primesEquiv w := by simp [primeCorr]
  obtain ⟨c, hc⟩ := padic_ccast h
  refine ⟨((adicCompletion.padicEquiv (primeCorr w)).trans c).trans
    (adicCompletion.padicEquiv w).symm, fun x => ?_⟩
  rw [← padicEquiv_mem w, ← padicEquiv_mem (primeCorr w), ← hc]
  change adicCompletion.padicEquiv w ((adicCompletion.padicEquiv w).symm _) ∈ _ ↔ _
  rw [ContinuousAlgEquiv.apply_symm_apply]
  rfl
end GlobalTheory.AdeleZ
