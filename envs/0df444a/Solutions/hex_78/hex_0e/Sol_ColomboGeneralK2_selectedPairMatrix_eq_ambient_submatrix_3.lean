-- Prove2me | solution 3 for ColomboGeneralK2.selectedPairMatrix_eq_ambient_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:43:57.781962+00:00
-- url     : https://prove2.me/submissions/2f6bb46b-798f-431b-8150-b8c792b222e2

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [LinearOrder I]
theorem solution {m : Nat}
    (Z : I → Fin (2 * m) → Fin 2 → R) (S : Finset I) (hs : S.card = m) :
    selectedPairMatrix Z (sortedPairVectorOfCard S hs) =
      (ambientPairMatrix Z S).submatrix id (selectedPairColumnEquiv S hs) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold selectedPairMatrix; try unfold sortedPairVectorOfCard; try unfold ambientPairMatrix; first | rfl | omega | ring | norm_num | simp_all | grind)
