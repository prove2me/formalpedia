-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.remainderData1_10_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T21:02:01.27096+00:00
-- url     : https://prove2.me/submissions/24cfffe3-5e97-4827-bd3c-31ed697def11

import Mathlib
import Definitions.hex_66.hex_bb.Def_OAIQ334E021

section
-- module Solutions.OAIQ334_EU.Triangular_Signs_RemainderData1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma remainderData1_10_calc_eu_oai (j : Fin 31) : remainderBox 1 0 1 j (taylorNormTable 1 0 j)=remainderData1_10 j := by
  revert j
  decide +kernel
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.remainderData1_10_calc_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.remainderData1_10_calc_eu_oai
