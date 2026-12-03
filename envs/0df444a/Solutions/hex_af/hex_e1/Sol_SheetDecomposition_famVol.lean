-- Prove2me | solution 1 for SheetDecomposition.famVol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:48:16.348568+00:00
-- url     : https://prove2.me/submissions/b8cf1043-0bd6-4da9-bd0e-1dde5bd37c75

import Definitions.hex_14.hex_46.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolMoeb
import Definitions.hex_a6.hex_8f.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolStdZ
import Definitions.hex_58.hex_38.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolModel
import Definitions.hex_32.hex_54.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolArith
import Definitions.hex_41.hex_a0.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolLevel
import Definitions.hex_c4.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolFam
import Definitions.hex_37.hex_80.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolRed
import Definitions.hex_bd.hex_74.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVol
import Theorems.hex_bf.hex_8f.Thm_SheetDecomposition_arithIdx
import Theorems.hex_bb.hex_d9.Thm_SheetDecomposition_famVol_of
import Theorems.hex_8e.hex_b1.Thm_SheetDecomposition_levelDict
import Theorems.hex_eb.hex_00.Thm_SheetDecomposition_moebVol
import Theorems.hex_e7.hex_3f.Thm_SheetDecomposition_stdModel_of
import Theorems.hex_14.hex_73.Thm_SheetDecomposition_stdZ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SheetDecomposition
namespace SheetDecomposition
theorem _root_.solution : FamVol := famVol_of moebVol (stdModel_of stdZ) arithIdx levelDict
end SheetDecomposition
