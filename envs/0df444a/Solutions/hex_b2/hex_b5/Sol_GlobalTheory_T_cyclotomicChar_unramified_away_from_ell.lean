-- Prove2me | solution 1 for GlobalTheory.T.cyclotomicChar_unramified_away_from_ell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:29:35.553456+00:00
-- url     : https://prove2.me/submissions/04e0bc65-abe5-46cc-8c9d-2226ab2d8903

import Mathlib
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharUnramifiedAwayFromEll
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_d5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharUnramifiedAwayFromEllStatement
import Theorems.hex_8d.hex_1b.Thm_GlobalTheory_CycUnram_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (i : D.nd.Loc) (v : HeightOneSpectrum (𝓞 D.host.E)), v ∉ placesOver D.host.E (D.nd.l i) → ∀ γ ∈ Ine (F := D.host.E) (D.nd.plOm.1 v), epsU D.nd i γ = 1 ∧ ∀ c, 1 ≤ c → c ≤ D.R.t → chiU D.nd i c γ = chiU D.nd i 1 γ := by
  first | exact @GlobalTheory.CycUnram.main | exact GlobalTheory.CycUnram.main | (intros; apply GlobalTheory.CycUnram.main <;> assumption)
end _root_.GlobalTheory.T
