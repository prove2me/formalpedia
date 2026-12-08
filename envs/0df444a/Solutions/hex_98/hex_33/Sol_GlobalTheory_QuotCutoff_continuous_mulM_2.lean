-- Prove2me | solution 2 for GlobalTheory.QuotCutoff.continuous_mulM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:30:38.87563+00:00
-- url     : https://prove2.me/submissions/804e4546-e29d-4133-ab6c-cb159ebeca5d

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_84.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPosStatement
import Definitions.hex_4c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormalisedCutoff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory
open GlobalTheory.QuotCutoff
theorem solution {m : ℕ} : Continuous (fun p : PI.MtM m × PI.MtM m => mulM p.1 p.2) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold PI.MtM; try unfold mulM; first | fun_prop | continuity | measurability | simp_all | aesop)
