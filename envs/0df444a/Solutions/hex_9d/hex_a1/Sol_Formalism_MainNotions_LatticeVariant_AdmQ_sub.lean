-- Prove2me | solution 1 for Formalism.MainNotions.LatticeVariant.AdmQ.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:03:32.075222+00:00
-- url     : https://prove2.me/submissions/b838b54b-081d-401c-8208-5f4fcc218558

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism.MainNotions.IntegralHeckeForms (HkIdx hkO)
open scoped TensorProduct
variable {D : Formalism.BasicNotions.D7}
variable {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable (Y : NExp D.R D.host D.what₂ D.LL0 N X)
variable {Y}
namespace Formalism.MainNotions.LatticeVariant
namespace AdmQ
theorem _root_.solution (h12 : AugmentationCompatibility Y) {i : X.Tw} {M : ℕ} {Q' Q : Finset (PlE D.host)} (hi : X.NonzeroIndexPlace i) (hs : Q' ⊆ Q)
    (hQ : AdmQ Y i Q M) (hQ' : ConjCl Q') : AdmQ Y i Q' M := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hQ
  refine ⟨fun P hP => h1 P (hs hP), Finset.disjoint_of_subset_left hs h2, hQ', ?_, fun P hP => h5 P (hs hP)⟩
  intro P hP A' hA'
  obtain ⟨σ, hσ, hv⟩ := h4 P (hs hP) A' hA'
  refine ⟨σ, hσ, ?_⟩
  rw [← (h12 i hi M).1 Q' Q hs h3 hQ' h4 σ]
  exact hv
end AdmQ
end Formalism.MainNotions.LatticeVariant
