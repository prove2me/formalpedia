-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr1_0_0_16_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T05:33:23.1359+00:00
-- url     : https://prove2.me/submissions/e9fd2f2d-9c25-4eed-818f-d097ff9e7df8

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorRows10
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr1_0_0_16_calc_x_oai (r : Fin 8) : taylorRowBox 1 0 0 16 r = tr1_0_0_16 r := by
  revert r
  decide +kernel
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr1_0_0_16_calc_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tr1_0_0_16_calc_x_oai
