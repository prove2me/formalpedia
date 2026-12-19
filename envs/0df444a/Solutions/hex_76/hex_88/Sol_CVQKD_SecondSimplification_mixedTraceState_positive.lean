-- Prove2me | solution 1 for CVQKD.SecondSimplification.mixedTraceState_positive
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:26:24.804707+00:00
-- url     : https://prove2.me/submissions/52bb04b5-0952-4dca-bdfa-12ea5bed57ec

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_6a.hex_fe.Def_CVQKD_Channels_Protocol
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_95.hex_0a.Def_CVQKD_Parallel_SourceReplacement_Regrouping
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_68.hex_e4.Def_CVQKD_Purification_SeparableTensor
import Definitions.hex_cc.hex_87.Def_CVQKD_SecondSimplification_SourceLimit
import Definitions.hex_f6.hex_26.Def_CVQKD_SecondSimplification_SourcePM
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_20.hex_e6.Thm_CVQKD_SecondSimplification_sourceTraceLimit_positive

noncomputable section

/-! Actual native prepare-and-measure consumers of the trace-norm source
limit. The physical channel, preparation law, retained records and final output
definitions are unchanged. The old source-series compatibility bridge is not
used to derive the replacement source or native output identities. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Channels CVQKD.Fock CVQKD.Purification CVQKD.Parallel.SourceReplacement CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Security CVQKD.Parallel.Reconciliation ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

theorem solution (n : ℕ) (p : Parameter) (N : BlockChannel n E) :
    Positive (mixedTraceState n p N) := sandwichMap_positive _ (sourceTraceLimit_positive n p N)
