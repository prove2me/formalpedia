-- Prove2me | solution 1 for SquareMaximality.matrixTreeTheorem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:26:38.922657+00:00
-- url     : https://prove2.me/submissions/59f07e56-117d-4475-8f57-009a2aaed799

import Definitions.hex_4e.hex_1d.Def_SquareMaximality_Paper
import Definitions.hex_bd.hex_cd.Def_SquareMaximality_Theorem
import Theorems.hex_72.hex_a0.Thm_SquareMaximality_labeledMultigraphCofactorInput


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
universe uV uE
namespace SquareMaximality
theorem _root_.solution :
    LabeledMultigraphCofactorInput.{uV, uE} :=
  labeledMultigraphCofactorInput
end SquareMaximality
