-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.conj_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:16:23.694285+00:00
-- url     : https://prove2.me/submissions/290c0d7c-cb8c-492b-a609-89fe7ccf752f

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm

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
theorem _root_.solution (P Q : Matrix n n K) (h1 : P * Q = 1) (X : Matrix n n K) :
    P * X * Q - 1 = P * (X - 1) * Q := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1]
end Formalism.MainNotions.N.K.Norm
