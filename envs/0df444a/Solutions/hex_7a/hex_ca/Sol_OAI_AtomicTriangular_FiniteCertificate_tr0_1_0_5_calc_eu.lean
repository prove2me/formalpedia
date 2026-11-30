-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr0_1_0_5_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T13:34:47.360028+00:00
-- url     : https://prove2.me/submissions/168700c4-339a-4060-a4ac-024a1d64163b

import Mathlib
import Definitions.hex_86.hex_fd.Def_OAIQ334E023

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorRows01
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr0_1_0_5_calc_eu_oai (r : Fin 8) : taylorRowBox 0 1 0 5 r = tr0_1_0_5 r := by
  revert r
  decide +kernel
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr0_1_0_5_calc_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tr0_1_0_5_calc_eu_oai
