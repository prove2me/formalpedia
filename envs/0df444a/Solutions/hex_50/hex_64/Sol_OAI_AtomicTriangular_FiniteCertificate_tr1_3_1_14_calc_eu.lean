-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr1_3_1_14_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T21:16:42.167217+00:00
-- url     : https://prove2.me/submissions/0ccce0c3-ae84-4e81-a91c-ca082527f81c

import Mathlib
import Definitions.hex_86.hex_fd.Def_OAIQ334E023

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorRows13
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr1_3_1_14_calc_eu_oai (r : Fin 8) : taylorRowBox 1 3 1 14 r = tr1_3_1_14 r := by
  revert r
  decide +kernel
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr1_3_1_14_calc_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tr1_3_1_14_calc_eu_oai
