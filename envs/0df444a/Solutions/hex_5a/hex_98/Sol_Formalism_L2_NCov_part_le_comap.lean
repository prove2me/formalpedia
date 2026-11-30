-- Prove2me | solution 1 for Formalism.L2.NCov.part_le_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:22:56.321044+00:00
-- url     : https://prove2.me/submissions/68ef27d6-d609-4645-a7fd-7081de168d54

import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
import Theorems.hex_ec.hex_bb.Thm_Formalism_L2_NCov_W_le_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain Module Module.End
open Formalism Formalism.L2 Formalism.L2.NCov
variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] {S : Set (End K V)} [IsLocalRing O]
namespace Formalism.L2.NCov
theorem _root_.solution (hS : ∀ a ∈ S, ∀ b ∈ S, Commute a b) {t : End K V} (ht : t ∈ Algebra.adjoin O S)
    (𝔪 : Ideal (Algebra.adjoin O S)) : part _ 𝔪 ≤ (part _ 𝔪).comap t :=
  iSup₂_le fun ψ hψ => (W_le_comap hS ht _).trans (Submodule.comap_mono
    (le_iSup₂_of_le (f := fun (ψ' : Algebra.adjoin O S →ₐ[O] O) (_ : cls ψ' = 𝔪) => W _ (pt ψ')) ψ hψ le_rfl))
end Formalism.L2.NCov
