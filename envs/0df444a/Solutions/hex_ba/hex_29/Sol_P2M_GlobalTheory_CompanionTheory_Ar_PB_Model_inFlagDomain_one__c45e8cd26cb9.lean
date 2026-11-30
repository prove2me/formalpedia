-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_PB_Model_inFlagDomain_one__c45e8cd26cb9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:22:42.246369+00:00
-- url     : https://prove2.me/submissions/dd0216c7-4242-437c-9056-e7f0fe23619f

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_af.hex_1b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GramSignatureTwoOneEntryZeroZero
import Theorems.hex_32.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_gramOf_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Model
open Matrix
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.PB.Model
theorem _root_.solution (N j : ℕ) : InFlagDomain N j 1 := by
  refine ⟨by simp, ?_⟩
  have : -gramHead (sigForm N j) (N - j) (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    ext a b
    simp only [gramHead, gramOf_one, Matrix.neg_apply, submatrix_apply, diagonal_apply, Matrix.one_apply, sigForm]
    by_cases h : a = b
    · subst h; simp [a.2]
    · have : a.1 ≠ b.1 := fun e => h (Subtype.ext e)
      simp [h, this]
  rw [this]; exact PosDef.one
end GlobalTheory.CompanionTheory.Ar.PB.Model
