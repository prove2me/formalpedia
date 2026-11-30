-- Prove2me | solution 1 for MazurTransfer.order49_recurrence1_inner5_shift_row_band_recurrence1ShiftTerm5Band10_eq
-- status  : ACCEPTED   (prove)
-- author  : @Vas
-- created : 2026-10-07T08:45:52.72563+00:00
-- url     : https://prove2.me/submissions/57c5f90f-dbc0-4955-ba37-7731b965f2cd

import Definitions.hex_49.hex_f2.Def_MazurTransfer_Order49Recurrence1Inner5ExactHelperData
import Definitions.hex_20.hex_9d.Def_MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart0
import Definitions.hex_2e.hex_e8.Def_MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart1
import Definitions.hex_d1.hex_d1.Def_MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart10
import Definitions.hex_f4.hex_ef.Def_MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart11
import Definitions.hex_46.hex_69.Def_MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart2
import Definitions.hex_57.hex_5e.Def_MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart3
import Definitions.hex_32.hex_74.Def_MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart4
import Definitions.hex_48.hex_0b.Def_MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart5
import Definitions.hex_2f.hex_35.Def_MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart6
import Definitions.hex_bd.hex_32.Def_MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart7
import Definitions.hex_81.hex_78.Def_MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart8
import Definitions.hex_ac.hex_7c.Def_MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart9
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0
open Polynomial
open _root_.MazurTorsion
open _root_.MazurTorsion.Kubert
namespace H5
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/





open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section



















































































































































































































































































































































































private theorem recurrence1ShiftTerm5Band10_eq :
    MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Band10 = MazurTransfer.Order49Recurrence1Inner5ExactHelperData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Block10 := by
  unfold MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Band10 MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band10 MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band10
  unfold MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row2Band10 MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band10
  unfold MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band10 MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row5Band10
  unfold MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row6Band10 MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row7Band10
  unfold MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row8Band10 MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band10
  unfold MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row10Band10 MazurTransfer.Order49Recurrence1Inner5ExactHelperData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Block10
  ring



















































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end H5

theorem solution :
    MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Band10 = MazurTransfer.Order49Recurrence1Inner5ExactHelperData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Block10 := by
  exact H5.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Band10_eq
#print axioms solution
