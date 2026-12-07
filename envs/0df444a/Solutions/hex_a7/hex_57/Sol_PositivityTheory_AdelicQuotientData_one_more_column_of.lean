-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.one_more_column_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:47:56.593855+00:00
-- url     : https://prove2.me/submissions/9b47b3c6-4b52-495b-82ec-090eb1d7fa4e

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_e1.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableInnerIBlkU
import Definitions.hex_30.hex_fd.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_OneMoreColumnOf
import Theorems.hex_fe.hex_e3.Thm_GlobalTheory_CompanionTheory_RS_ColN_one_more_column


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.AdelicQuotientData
namespace PositivityTheory.AdelicQuotientData
theorem _root_.solution : D0 → N0 → N1 → N3 → ColumnConjugationMeasure → OneMoreAdelicColumn := @GlobalTheory.CompanionTheory.RS.ColN.one_more_column
end PositivityTheory.AdelicQuotientData
