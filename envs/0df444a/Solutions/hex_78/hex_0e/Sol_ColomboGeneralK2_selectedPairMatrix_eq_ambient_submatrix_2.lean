-- Prove2me | solution 2 for ColomboGeneralK2.selectedPairMatrix_eq_ambient_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:28:29.422715+00:00
-- url     : https://prove2.me/submissions/45f6e744-c33c-4d34-a127-6191ad3d46df

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [LinearOrder I]
theorem solution {m : Nat}
    (Z : I → Fin (2 * m) → Fin 2 → R) (S : Finset I) (hs : S.card = m) :
    selectedPairMatrix Z (sortedPairVectorOfCard S hs) =
      (ambientPairMatrix Z S).submatrix id (selectedPairColumnEquiv S hs) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
