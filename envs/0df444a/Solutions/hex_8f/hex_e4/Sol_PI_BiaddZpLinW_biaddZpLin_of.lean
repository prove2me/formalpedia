-- Prove2me | solution 1 for PI.BiaddZpLinW.biaddZpLin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:28:20.538163+00:00
-- url     : https://prove2.me/submissions/fdf3c4b9-c951-499b-9ce4-2968e121a370

import Definitions.hex_fd.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BiadditivePadicLinear_Cont2
import Definitions.hex_02.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DiagonalPadicSubstitution_CoeffPowMulPowEqZeroOfLt
import Definitions.hex_3f.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DiagonalPadicSubstitution_PowerSeriesDiagonalLinear
import Definitions.hex_7c.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DiagonalPadicSubstitution_SubstOpsHolds
import Definitions.hex_45.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DiagonalPadicSubstitution_CoeffOneLNeZero
import Definitions.hex_ae.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BiadditivePadicLinear_BiaddZpLinOf
import Theorems.hex_98.hex_6b.Thm_PI_BiaddZpLinW_t3
import Theorems.hex_24.hex_03.Thm_PI_BiaddZpLinW_natCase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.BiaddZpLinW
open PI.BiaddZpLin
variable {p : ℕ} [Fact p.Prime]
namespace PI.BiaddZpLinW
theorem _root_.solution (hC : Cont2) : PI.BiaddZpLin.Target := by
  intro p _ l ex ph hex hlex hgrp hbi n
  exact hC p l ex ph hex (t3 p l ex hex hlex).1 (fun k => (natCase l ex ph hex hlex hgrp hbi k).2) n
end PI.BiaddZpLinW
