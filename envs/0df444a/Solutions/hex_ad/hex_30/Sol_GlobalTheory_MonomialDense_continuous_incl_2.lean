-- Prove2me | solution 2 for GlobalTheory.MonomialDense.continuous_incl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:06:27.019483+00:00
-- url     : https://prove2.me/submissions/4d070a62-abc8-49ab-965d-359866f353e9

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_eb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMeasureOfBoundedMoments
import Definitions.hex_b9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMahlerExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership
open GlobalTheory GlobalTheory.MonomialDense
open GlobalTheory.MultiMahler
variable {p : ℕ} [Fact p.Prime]
theorem solution : Continuous (incl p) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold incl; first | fun_prop | continuity | measurability | simp_all | aesop)
