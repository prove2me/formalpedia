-- Prove2me | solution 1 for CVQKD.Channels.sourceState_alice
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:17:51.874534+00:00
-- url     : https://prove2.me/submissions/5a58a36b-fb59-497d-8ccf-01dd98330789

import Definitions.hex_be.hex_03.Def_CVQKD_Channels_Algebra
import Definitions.hex_7a.hex_ff.Def_CVQKD_Channels_ConditionalSource
import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_95.hex_c1.Def_CVQKD_Channels_SourceSeries
import Definitions.hex_73.hex_32.Def_CVQKD_Channels_SourceState
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_a8.hex_bb.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_99.hex_d3.Thm_CVQKD_Channels_finiteSourceOutput_conditional
import Theorems.hex_55.hex_b3.Thm_CVQKD_TraceClass_HermitianTC_rankOneHermitian_smul_complex

noncomputable section

section
/-! Exact conditional mixed source identity. Limits of channel inputs use the
genuine Hermitian trace norm and its proved continuous channel action. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter
namespace CVQKD.Channels
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.Parallel.SourceReplacement CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {G : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

private theorem sourceOperator_conditional (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (x : Space (Fin n)) :
    ambientCross (eveBra x) (eveBra x) (sourceOperator n p N) =
      operator (N.hermitian (rankOneHermitian (eveBra x (source n p)))) := by
  have hleft := (ambientCross (eveBra (E := G) x) (eveBra x)).continuous.tendsto
    (sourceOperator n p N) |>.comp (finiteSourceOutput_operator_tendsto n p N)
  have hright := (operatorCLM (H := G)).continuous.tendsto
    (N.hermitian (rankOneHermitian (eveBra x (source n p)))) |>.comp
    ((N.hermitian.continuous.tendsto _).comp
      (continuous_rankOneHermitian.tendsto _ |>.comp (conditionalCutoff_tendsto n p x)))
  have he (L : ℕ) : ambientCross (eveBra (E := G) x) (eveBra x)
      (finiteSourceOutput n p N L).val =
      operator (N.hermitian (rankOneHermitian (conditionalCutoff n p L x))) := by
    exact congrArg (fun T : TC G => T.val) (finiteSourceOutput_conditional n p N L x)
  simp only [Function.comp_def, he] at hleft
  exact tendsto_nhds_unique hleft hright

/-- Every full Alice bra commutes with the constructed mixed source action. -/
private theorem sourceState_conditional (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (x : Space (Fin n)) :
    sandwichMap (eveBra x) (sourceState n p N) =
      N.hermitian (rankOneHermitian (eveBra x (source n p))) := by
  apply operator_injective
  exact sourceOperator_conditional n p N x
end CVQKD.Channels
end

/-! Exact conditional mixed source identity. Limits of channel inputs use the
genuine Hermitian trace norm and its proved continuous channel action. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter
open CVQKD
open CVQKD.Channels
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.Parallel.SourceReplacement CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {G : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem solution (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (x : Outcome n) :
    sandwichMap (eveBra (opticalCoherent x)) (sourceState n p N) =
      conditionalScalar n p x ^ 2 •
        N.hermitian (rankOneHermitian (opticalCoherent (preparation n p x))) := by
  rw [sourceState_conditional, aliceBra_source, rankOneHermitian_smul_complex, map_smul]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
