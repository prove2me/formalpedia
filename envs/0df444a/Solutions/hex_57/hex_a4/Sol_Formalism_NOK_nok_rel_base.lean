-- Prove2me | solution 1 for Formalism.NOK.nok_rel_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:52:50.287308+00:00
-- url     : https://prove2.me/submissions/c4260204-4cc6-42ff-aa79-665cc61b1dc4

import Definitions.hex_ac.hex_84.Def_Formalism_GaussValuationBounds_GaussValueContraction_ExponentSumIdentity
import Definitions.hex_14.hex_78.Def_Formalism_GaussValuationBounds_GaussValueContraction_WStepContract
import Definitions.hex_39.hex_ff.Def_Formalism_GaussValuationBounds_GaussValueContraction_SigBound
import Definitions.hex_89.hex_17.Def_Formalism_GaussValuationBounds_GaussValueContraction_TruncationExponentBounds
import Definitions.hex_5a.hex_d5.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussValueContractionProofFactVariant
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Definitions.hex_7a.hex_7e.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussValueContractionProofFactBis
import Definitions.hex_06.hex_79.Def_Formalism_GaussValuationBounds_GaussValueContraction_KapBoundProof
import Definitions.hex_b4.hex_ad.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussMul
import Definitions.hex_13.hex_18.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussBasic
import Definitions.hex_08.hex_bb.Def_Formalism_GaussValuationBounds_GaussValueContraction_LemmaCVal
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Theorems.hex_dc.hex_5a.Thm_Formalism_NOK_phiIterX_proof
import Theorems.hex_b0.hex_ba.Thm_Formalism_NOK_psIdeal_proof
import Theorems.hex_3e.hex_c7.Thm_Formalism_NOK_scaledPowMemSpan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK
namespace Formalism.NOK
theorem _root_.solution {O A : Type} [CommRing O] [CommRing A] [Algebra O A]
    (B : Formalism.WachCohomologyFacts.Base O A) (hℓ : 3 ≤ B.ℓ) (E M j r : ℕ) (hj : 1 ≤ j) :
    (B.ℓ : A) ^ sigNOK B.ℓ E M j * ((⇑B.φ)^[j] B.X) ^ r ∈
      Ideal.span {(B.ℓ : A) ^ (r + padicValNat B.ℓ r.factorial),
        B.X ^ M * ∏ s ∈ Finset.range j, B.p s ^ E} := by
  have : Fact B.ℓ.Prime := ⟨B.hℓ⟩
  obtain ⟨v, -, hv⟩ := phiIterX_proof O A B j
  rw [hv]
  exact scaledPowMemSpan A B.ℓ hℓ B.X v B.p E M j hj (psIdeal_proof O A B (j - 1)) r
end Formalism.NOK
