-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.splitMat_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:59:05.84336+00:00
-- url     : https://prove2.me/submissions/51a23d4f-17f1-4a8c-b82b-e45511311236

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
variable {O : Type} [CommRing O] {r t : ℕ}
namespace Formalism.MainNotions.N.K.Norm
theorem _root_.solution {O' : Type} [CommRing O'] (f : O →+* O') (A : Matrix (Fin r) (Fin r) O) (d : Fin t → O) :
    (splitMat A d).map f = splitMat (A.map f) (fun c => f (d c)) := by
  rw [splitMat, splitMat, Matrix.reindex_apply, Matrix.reindex_apply, ← Matrix.submatrix_map, Matrix.fromBlocks_map,
    Matrix.map_zero _ f.map_zero, Matrix.map_zero _ f.map_zero, Matrix.diagonal_map f.map_zero]
end Formalism.MainNotions.N.K.Norm
