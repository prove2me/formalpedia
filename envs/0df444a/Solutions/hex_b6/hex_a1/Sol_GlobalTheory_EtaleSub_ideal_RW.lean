-- Prove2me | solution 1 for GlobalTheory.EtaleSub.ideal_RW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:39:25.608538+00:00
-- url     : https://prove2.me/submissions/2a845c09-7d43-4660-b88a-ea8115175efb

import Mathlib
import Definitions.hex_94.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExactOfTieLattice
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_9a.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubOfMemSpan
import Definitions.hex_79.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FaithfullyFlatOfTie
import Theorems.hex_90.hex_4a.Thm_GlobalTheory_EtaleSub_ideal_WCb
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_eb.hex_ad.Thm_GlobalTheory_EtaleExact_finite_OL
import Theorems.hex_8e.hex_52.Thm_GlobalTheory_EtaleExact_free_OL
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_EtaleSub_ideal_le_span
import Theorems.hex_6a.hex_22.Thm_GlobalTheory_WittTensorFixed_main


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
theorem _root_.solution (LL : FinExt l) (I : Ideal (RW LL)) (hI : ∀ x ∈ I, φRW LL x ∈ I) :
    I ≤ Ideal.span {x | x ∈ I ∧ φRW LL x = x} :=
  haveI := free_OL LL
  haveI := finite_OL LL
  ideal_le_span (frobW l) (GlobalTheory.ArtinSchreierWitt.main l).1 (fun I _ => ideal_WCb I) I hI
end GlobalTheory.EtaleSub
