-- Prove2me | solution 1 for GlobalTheory.FitHecke.commute_gens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:28:29.63201+00:00
-- url     : https://prove2.me/submissions/7309ef83-158a-44bd-84f3-9504ad375eb1

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.FitHecke
variable {D : D7} {M : MtFam D}
namespace GlobalTheory.FitHecke
theorem _root_.solution (T : NormalizedLocalCompatibility D M) (hstd : HeckeStd T.B) {j : ℕ} (w : D.what₂.places.Pl) (a1 : 1 ≤ j) (a2 : j ≤ D.R.m) :
    ∀ a ∈ heckeGens T.B j w, ∀ b ∈ heckeGens T.B j w, Commute a b := by
  rintro a ⟨v1, k1, hg1, rfl⟩ b ⟨v2, k2, hg2, rfl⟩
  exact (hstd _ _ a1 a2).1 v1 k1 v2 k2 hg1 hg2
end GlobalTheory.FitHecke
