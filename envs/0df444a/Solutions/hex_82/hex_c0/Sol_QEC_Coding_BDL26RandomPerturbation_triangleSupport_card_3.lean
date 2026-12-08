-- Prove2me | solution 3 for QEC.Coding.BDL26RandomPerturbation.triangleSupport_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:24.221333+00:00
-- url     : https://prove2.me/submissions/3c99da26-60d6-4af9-a331-4a0a3765b848

import Definitions.hex_93.hex_41.Def_QEC_Coding_FiniteAlternatingConstruction_BoundedValence
import Definitions.hex_c7.hex_80.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementEmbeddingCoordinates
import Definitions.hex_6e.hex_5d.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_Incidence
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RandomPerturbation
open BDL26FiniteTannerSquare BDL26BoundedValence BDL26ReplacementEmbedding
theorem solution (P : TannerSquarePresentation) (t : Triangle P) :
    (triangleSupport P t).card = 3 := by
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
  | (try unfold triangleSupport; try unfold card; first | rfl | omega | ring | norm_num | simp_all | grind)
