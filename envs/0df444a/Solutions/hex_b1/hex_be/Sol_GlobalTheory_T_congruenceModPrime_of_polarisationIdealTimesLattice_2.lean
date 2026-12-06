-- Prove2me | solution 2 for GlobalTheory.T.congruenceModPrime_of_polarisationIdealTimesLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:44:12.01132+00:00
-- url     : https://prove2.me/submissions/ca1f7b28-9743-4f07-b4f6-a2bfa7ce5cf8

import Mathlib
import Definitions.hex_09.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CongruenceModPrimeOfPolarisationIdealTimesLattic
import Mathlib
import Definitions.hex_73.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThPDatumEq
import Definitions.hex_83.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CongruenceModPrimeOfPolarisationIdealTimesLatticStatement
import Theorems.hex_f6.hex_63.Thm_GlobalTheory_LevkLoc_congr_of_isAA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) {k : ℕ} (Λ ΛT : Lt D.host.E k) (P : Ideal (𝓞 D.host.E)), P.IsPrime → IsAA Λ ΛT → ∀ m : Matrix (Fin k) (Fin k) (AfE D), (∀ u ∈ hatV Λ, m *ᵥ u - u ∈ hatV (P • Λ)) → ∃ b : 𝓞 D.host.E, b ∉ P ∧ ∀ u ∈ hatV ΛT, ((1 : Af D.host.F) ⊗ₜ[D.host.F] (b : D.host.E)) • (m *ᵥ u - u) ∈ hatV (P • ΛT) := by
  first | exact @GlobalTheory.LevkLoc.congr_of_isAA | exact GlobalTheory.LevkLoc.congr_of_isAA | (intros; apply GlobalTheory.LevkLoc.congr_of_isAA <;> assumption)
end _root_.GlobalTheory.T
