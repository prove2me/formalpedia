-- Prove2me | solution 1 for GlobalTheory.FitHecke.off_mapsTo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:16:52.659479+00:00
-- url     : https://prove2.me/submissions/2b829bfa-c13b-4629-b4cb-705f03c5464d

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
import Theorems.hex_3f.hex_85.Thm_GlobalTheory_FitHecke_W_mapsTo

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
open Formalism.L2.NCov Module Module.End
variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] [IsLocalRing O] {S : Set (End K V)}
namespace GlobalTheory.FitHecke
theorem _root_.solution (hS : ∀ a ∈ S, ∀ b ∈ S, Commute a b) (𝔪 : Ideal (Algebra.adjoin O S)) (t : Algebra.adjoin O S)
    {y : V} (hy : y ∈ off (Algebra.adjoin O S) 𝔪) : (t : End K V) y ∈ off (Algebra.adjoin O S) 𝔪 := by
  have hle : off (Algebra.adjoin O S) 𝔪 ≤ (off (Algebra.adjoin O S) 𝔪).comap (t : End K V) := by
    refine iSup₂_le fun ψ hψ => ?_
    intro x hx
    exact (le_iSup₂ (f := fun (ψ : Algebra.adjoin O S →ₐ[O] O) (_ : cls ψ ≠ 𝔪) => W (Algebra.adjoin O S) (pt ψ)) ψ hψ)
      (W_mapsTo hS _ t hx)
  exact hle hy
end GlobalTheory.FitHecke
