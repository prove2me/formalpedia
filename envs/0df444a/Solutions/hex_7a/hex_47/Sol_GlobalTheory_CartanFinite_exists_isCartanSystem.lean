-- Prove2me | solution 1 for GlobalTheory.CartanFinite.exists_isCartanSystem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:34:55.231418+00:00
-- url     : https://prove2.me/submissions/5dfd5489-ec27-4375-8c7b-25cd17d91e8e

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_53.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCartanSystem
import Theorems.hex_ab.hex_59.Thm_GlobalTheory_CartanFinite_exists_isEigenbasis_gram
import Theorems.hex_ef.hex_25.Thm_GlobalTheory_CartanFinite_conj_of_gram_eq
import Theorems.hex_b0.hex_dd.Thm_GlobalTheory_CartanFinite_exists_system
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar IsSqIntIrr)
open GlobalTheory.Orb (ujMat ujRep CcMat IsBiFinite IsUnitEquiv IsCharFn IsRegSS cent HasOrbInt quotMeas)
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open GlobalTheory.HCChar GlobalTheory.Published GlobalTheory.Published.Langlands
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CartanFinite
variable {n : ℕ}
variable {ε : Fin n → Bool}
namespace GlobalTheory.CartanFinite
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool), ∃ 𝒯 : Finset (Subgroup (UJ ε)), IsCartanSystem 𝒯 := by
  intro n ε
  refine exists_system (ι := Fin n → Fin n → ({0, 1, -1} : Finset ℂ)) (fun T i => ∃ (s : UJ ε) (g : GL (Fin n) ℂ),
    T = cent s ∧ IsEigenbasis (ujMat ε s) g ∧ ∀ a b, (g.1ᴴ * Jm ε * g.1) a b = i a b) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨g, hg, hG⟩ := exists_isEigenbasis_gram hs
    exact ⟨fun a b => ⟨_, hG a b⟩, s, g, rfl, hg, fun _ _ => rfl⟩
  · rintro _ _ i ⟨s, g, rfl, hg, hG⟩ ⟨s', g', rfl, hg', hG'⟩
    exact conj_of_gram_eq hg hg' (Matrix.ext fun a b => (hG a b).trans (hG' a b).symm)
end GlobalTheory.CartanFinite
