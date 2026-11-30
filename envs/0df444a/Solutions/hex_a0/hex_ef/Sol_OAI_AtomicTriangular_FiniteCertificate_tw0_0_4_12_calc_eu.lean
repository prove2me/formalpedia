-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tw0_0_4_12_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T21:54:50.745585+00:00
-- url     : https://prove2.me/submissions/5f70bbd3-99a3-4094-85be-026a9681ec33

import Mathlib
import Definitions.hex_96.hex_c2.Def_OAIQ334E025

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorWave004
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw0_0_4_12_calc_eu_oai (j : Fin 31) : taylorWaveBox 0 0 4 12 j = tw0_0_4_12 j := by
  revert j
  decide +kernel

end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tw0_0_4_12_calc_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tw0_0_4_12_calc_eu_oai
