-- Prove2me | solution 1 for CVQKD.Channels.finiteSourceOutput_trace
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:58.209918+00:00
-- url     : https://prove2.me/submissions/fb760259-cc05-4123-8516-8cf7f96a0f4e

import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_85.hex_ed.Def_CVQKD_Channels_SourceApproximation
import Definitions.hex_95.hex_c1.Def_CVQKD_Channels_SourceSeries
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite

noncomputable section

/-! The actual mixed retained-Alice source is first constructed in complete
bounded operators. Positivity and its exact positive trace will establish its
membership in trace class, without assuming that subtype complete. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter
open CVQKD
open CVQKD.Channels
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne
open CVQKD.Parallel.SourceReplacement CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {G : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem solution (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (L : ℕ) :
    trace (finiteSourceOutput n p N L) =
      ((∑ d ∈ cutoffSet (Fin n) L, ‖sourceCoeff n p d‖ ^ 2 : ℝ) : ℂ) := by
  rw [finiteSourceOutput, includeEve_trace, N.finiteAmplification_trace,
    trace_rankOneTC, inner_self_eq_norm_sq_to_K]
  norm_cast
  simp only [PiLp.norm_sq_eq_of_L2, eveCutoffCoordinates_apply, source_apply,
    norm_smul, occupationKet_norm, mul_one, cutoffSet, Finset.sum_map,
    Function.Embedding.coeFn_mk]
  rfl
