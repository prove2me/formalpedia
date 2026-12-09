-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.isoProj_comm_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:39:23.88191+00:00
-- url     : https://prove2.me/submissions/df1c7231-5542-4045-afe6-813d6130223e

import Definitions.hex_aa.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_PlaneCoeff
import Definitions.hex_c3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_CommPresIsoSub
import Theorems.hex_6b.hex_95.Thm_Formalism_MainNotions_TestSideWords_E_pres_isoSub
import Theorems.hex_6c.hex_18.Thm_Formalism_MainNotions_TestSideWords_comm_isoProj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)
namespace Formalism.MainNotions.TestSideWords
theorem _root_.solution (ee : (Fin n → ℤ) → Module.End K V) (hee : ∀ mu, IsIsoProj E mu (ee mu))
    (hdec : ∀ G : V, ∃ T : Finset (Fin n → ℤ), G = ∑ mu ∈ T, ee mu G ∧ ∀ mu, ee mu G ∈ isoSub E mu)
    (lam : Fin n → ℤ) (a b : Fin n) : ee lam * E a b = E a b * ee lam :=
  comm_isoProj E (E a b) (fun mu => E_pres_isoSub E a b mu) ee hee hdec lam
end Formalism.MainNotions.TestSideWords
