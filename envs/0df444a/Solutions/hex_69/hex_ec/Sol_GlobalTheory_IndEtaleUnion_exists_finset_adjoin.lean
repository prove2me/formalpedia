-- Prove2me | solution 1 for GlobalTheory.IndEtaleUnion.exists_finset_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:06:41.187686+00:00
-- url     : https://prove2.me/submissions/4c2a2db4-9ffa-4a03-8a84-c1ed8f0c2ab4

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_d0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIndEtaleOfForallFinset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
noncomputable section
open GlobalTheory GlobalTheory.IndEtaleUnion
variable (A S : Type) [CommRing A] [CommRing S] [Algebra A S]
variable {A S}
namespace GlobalTheory.IndEtaleUnion
theorem _root_.solution (T : EtaleSub A S) :
    ∃ s : Finset S, Algebra.adjoin A (s : Set S) = T.1 := by
  haveI := T.2
  exact (Subalgebra.fg_iff_finiteType T.1).2 inferInstance
end GlobalTheory.IndEtaleUnion
