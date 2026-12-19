-- Prove2me | solution 1 for CVQKD.SecondSimplification.sourceTraceLimit_alice
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:18:32.491421+00:00
-- url     : https://prove2.me/submissions/7bd3cab8-7d00-44b3-8ba5-6c57c0446eed

import Definitions.hex_7a.hex_ff.Def_CVQKD_Channels_ConditionalSource
import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_85.hex_ed.Def_CVQKD_Channels_SourceApproximation
import Definitions.hex_f1.hex_86.Def_CVQKD_Channels_SourceConvergence
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_68.hex_e4.Def_CVQKD_Purification_SeparableTensor
import Definitions.hex_3b.hex_fb.Def_CVQKD_SecondSimplification_SourceFinite
import Definitions.hex_cc.hex_87.Def_CVQKD_SecondSimplification_SourceLimit
import Definitions.hex_44.hex_29.Def_CVQKD_SecondSimplification_TraceNormCompleteness
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_99.hex_d3.Thm_CVQKD_Channels_finiteSourceOutput_conditional
import Theorems.hex_4a.hex_dc.Thm_CVQKD_SecondSimplification_finiteSourceState_pair_bound
import Theorems.hex_55.hex_b3.Thm_CVQKD_TraceClass_HermitianTC_rankOneHermitian_smul_complex

noncomputable section

section
/-! The actual finite-ancillary outputs define a positive trace-one limit in
the genuine Hermitian trace norm. Only the source vector's squared-summable
coefficients enter this construction and its conditional identity. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter TopologicalSpace
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Channels CVQKD.Fock CVQKD.Purification CVQKD.Parallel.SourceReplacement CVQKD.VirtualSymmetry CVQKD.Heterodyne ContinuousLinearMap
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [SeparableSpace G]

omit [SeparableSpace G] in
private theorem finiteSourceState_cauchy (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) : CauchySeq (finiteSourceState n p N) := by
  have hc : CauchySeq (fun L => rankOneHermitian (evePhotonCutoff L (source n p))) :=
    ((continuous_rankOneHermitian.tendsto _).comp (evePhotonCutoff_tendsto (source n p))).cauchySeq
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨L,hL⟩ := Metric.cauchySeq_iff.mp hc ε hε
  refine ⟨L, fun i hi j hj => ?_⟩
  rw [dist_eq_norm]
  exact (finiteSourceState_pair_bound n p N i j).trans_lt
    (by simpa only [dist_eq_norm] using hL i hi j hj)

private theorem finiteSourceState_tendsto_traceLimit (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) :
    Tendsto (finiteSourceState n p N) atTop (𝓝 (sourceTraceLimit n p N)) :=
  (finiteSourceState_cauchy n p N).tendsto_limUnder

/-- Passing the bounded conditional sandwich and the channel contraction
through the trace-norm limit proves the full Alice-conditioned source identity. -/
private theorem sourceTraceLimit_conditional (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (x : Space (Fin n)) :
    sandwichMap (eveBra x) (sourceTraceLimit n p N) =
      N.hermitian (rankOneHermitian (eveBra x (source n p))) := by
  have he (L : ℕ) : sandwichMap (eveBra x) (finiteSourceState n p N L) =
      N.hermitian (rankOneHermitian (conditionalCutoff n p L x)) := by
    apply operator_injective
    exact congrArg (fun T : TC G => T.val) (finiteSourceOutput_conditional n p N L x)
  have hleft := (sandwichCLM (eveBra (E := G) x)).continuous.tendsto _ |>.comp
    (finiteSourceState_tendsto_traceLimit n p N)
  have hright := N.hermitian.continuous.tendsto _ |>.comp
    ((continuous_rankOneHermitian.tendsto _).comp (conditionalCutoff_tendsto n p x))
  change Tendsto (fun L => sandwichMap (eveBra x) (finiteSourceState n p N L)) atTop
    (𝓝 (sandwichMap (eveBra x) (sourceTraceLimit n p N))) at hleft
  simp only [he] at hleft
  exact tendsto_nhds_unique hleft hright
end CVQKD.SecondSimplification
end

/-! The actual finite-ancillary outputs define a positive trace-one limit in
the genuine Hermitian trace norm. Only the source vector's squared-summable
coefficients enter this construction and its conditional identity. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter TopologicalSpace
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Channels CVQKD.Fock CVQKD.Purification CVQKD.Parallel.SourceReplacement CVQKD.VirtualSymmetry CVQKD.Heterodyne ContinuousLinearMap
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [SeparableSpace G]

theorem solution (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (x : Outcome n) :
    sandwichMap (eveBra (opticalCoherent x)) (sourceTraceLimit n p N) =
      conditionalScalar n p x ^ 2 •
        N.hermitian (rankOneHermitian (opticalCoherent (preparation n p x))) := by
  rw [sourceTraceLimit_conditional, aliceBra_source, rankOneHermitian_smul_complex, map_smul]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
