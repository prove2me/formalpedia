-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr1_1_0_19_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T21:13:47.908448+00:00
-- url     : https://prove2.me/submissions/baeb0dcb-2729-4352-bce8-8b6f8a90161c

import Mathlib
import Definitions.hex_86.hex_fd.Def_OAIQ334E023

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorRows11
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr1_1_0_19_calc_eu_oai (r : Fin 8) : taylorRowBox 1 1 0 19 r = tr1_1_0_19 r := by
  revert r
  decide +kernel
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr1_1_0_19_calc_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tr1_1_0_19_calc_eu_oai
