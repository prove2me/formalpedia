-- Prove2me | solution 1 for GlobalTheory.FitHecke.phO_of_iota
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:13:32.661233+00:00
-- url     : https://prove2.me/submissions/2e2ac211-85ec-4180-b12e-e2a9e4b88ab9

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
import Theorems.hex_42.hex_26.Thm_GlobalTheory_FitHecke_iotaOC_injective
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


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
theorem _root_.solution (T : NormalizedLocalCompatibility D M) {j : ℕ} {w : D.what₂.places.Pl} {i i' : D.nd.Loc} (h : i ∈ D.nd.locs j w)
    (h' : i' ∈ D.nd.locs j w) (φ : D.nd.O i ≃+* D.nd.O i') (hφ : ∀ z, iotaOC D i z = iotaOC D i' (φ z))
    (z : D.nd.O i) : T.phO j w i' h' (φ z) = T.phO j w i h z := by
  have hinjC : Function.Injective (T.iotaC j w) := by
    intro a b hab
    obtain ⟨a', rfl⟩ := (T.phO j w i h).surjective a
    obtain ⟨b', rfl⟩ := (T.phO j w i h).surjective b
    rw [← T.iotaC_coh, ← T.iotaC_coh] at hab
    rw [iotaOC_injective i hab]
  apply hinjC
  rw [← T.iotaC_coh, ← T.iotaC_coh]
  exact (hφ z).symm
end GlobalTheory.FitHecke
