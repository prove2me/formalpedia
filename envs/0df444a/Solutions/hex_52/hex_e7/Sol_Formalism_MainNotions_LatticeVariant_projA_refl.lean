-- Prove2me | solution 1 for Formalism.MainNotions.LatticeVariant.projA_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:09:48.160971+00:00
-- url     : https://prove2.me/submissions/c7121626-c424-4dab-b094-a7afa7970f2f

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
import Theorems.hex_fe.hex_3c.Thm_Formalism_MainNotions_LatticeVariant_projA_single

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
namespace Formalism.MainNotions.LatticeVariant
theorem _root_.solution (i : X.Tw) {Q : Finset (PlE D.host)} (h : Q ⊆ Q) (M : ℕ) :
    projA i h M = AlgHom.id (X.O i) (LamO X i Q M) := by
  refine AddMonoidAlgebra.algHom_ext ?_ (Subsingleton.elim _ _)
  intro γ
  rw [projA_single]
  rfl
end Formalism.MainNotions.LatticeVariant
