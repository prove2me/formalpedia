-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.yg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:58:56.634558+00:00
-- url     : https://prove2.me/submissions/2e89d200-bd93-46ff-9948-321cdabe2450

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
  (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))) {ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))}
  {π : N.X i} {S : IdempotentChoiceData N i}
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution (γ : GE N) (x' : S.X') :
    yg N r S γ x' = (((chiU N i 1 γ)⁻¹ : (N.O i)ˣ) : N.O i) •
      ((((r (S.p x') γ : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) (N.O i)) - chi1 N i γ • 1) * Eel N S x') := by
  have : (((chiU N i 1 γ)⁻¹ : (N.O i)ˣ) : N.O i) * chi1 N i γ = 1 := Units.inv_mul _
  rw [sub_mul, smul_sub, smul_mul_assoc, one_mul, smul_smul, this, one_smul]
  rfl
end Formalism.MainNotions.SumRepresentations
