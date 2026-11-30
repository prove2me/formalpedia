-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.T2.unramified_H1_antitone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:15:07.197658+00:00
-- url     : https://prove2.me/submissions/4473694c-86b0-4387-b899-fa17c82b7902

import Definitions.hex_a1.hex_53.Def_Formalism_WachLatticeTwists_CupProductVanishing_StatVhEInChi
import Definitions.hex_9f.hex_cf.Def_Formalism_WachLatticeTwists_CupProductVanishing_CupProductProofs_CoboundaryTrivialActionZero
import Theorems.hex_f8.hex_66.Thm_Formalism_RepresentationBoundsCohomology_T2_unr_vanish

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism.NG
open Formalism.RepresentationBoundsCohomology.BR
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.T2
namespace Formalism.RepresentationBoundsCohomology.T2
theorem _root_.solution {O : Type*} [CommRing O] {Γ : Type*} [Group Γ] {M : Type*} [AddCommGroup M] [Module O M]
    (ρ : Representation O Γ M) (h : ∀ g m, ρ g m = m) {I J : Subgroup Γ} (hIJ : I ≤ J) : unrH1 ρ J ≤ unrH1 ρ I := by
  intro x hx
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
  show resH1 ρ I (Submodule.mkQ _ z) = 0
  have : restrictCocycles1 ρ I z = 0 := Subtype.ext (funext fun g => unr_vanish ρ h J z hx g (hIJ g.2))
  show (Submodule.mkQ _ (restrictCocycles1 ρ I z) : H1z (resRep ρ I)) = 0
  rw [this, map_zero]
end Formalism.RepresentationBoundsCohomology.T2
