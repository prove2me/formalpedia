-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.aeval_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:29:27.39044+00:00
-- url     : https://prove2.me/submissions/96c2938b-c580-4655-8848-24597bfe660e

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Norm
variable {O K : Type} [CommRing O] [CommRing K] [Algebra O K] {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.MainNotions.N.K.Norm
theorem _root_.solution (A : Matrix n n O) (p : Polynomial O) :
    (Polynomial.aeval A p).map (algebraMap O K) = Polynomial.aeval (A.map (algebraMap O K)) p := by
  have := Polynomial.aeval_algHom_apply ((Algebra.ofId O K).mapMatrix (m := n)) A p
  exact (this.trans (AlgHom.mapMatrix_apply _ _)).symm
end Formalism.MainNotions.N.K.Norm
