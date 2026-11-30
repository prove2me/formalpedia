-- Prove2me | solution 1 for P2M_ColomboGeneralK2_selectedPairMatrix_owner_cofactor_left__80dc69f61e05
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:21:16.675805+00:00
-- url     : https://prove2.me/submissions/fc9fc25d-c6ae-4a71-b138-3700649e8e6a

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Theorems.hex_fb.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_owner_cofactor_left

set_option autoImplicit true
open ColomboGeneralK2
variable {R I ρ : Type*}
namespace ColomboGeneralK2
theorem _root_.solution {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (pairs : List.Vector I (n + 1)) (h : Fin (n + 1)) (k : Fin (2 * n + 1)) :
    ((selectedPairMatrix Z pairs).submatrix Fin.succ
        ((pairColumnEquiv (n + 1)) (h, 0)).succAbove).submatrix
          k.succAbove (reducedPairCol h).succAbove =
      selectedPairMatrix (eraseFirstPartnerRows Z k) (erasePairVector pairs h) :=
  selectedPairMatrix_owner_cofactor_left Z pairs h k
end ColomboGeneralK2
