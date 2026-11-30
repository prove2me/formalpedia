-- Prove2me | solution 1 for MIPStarRE.QPBT.SubLineWitness.exists_avgOver_X_eq_mixture
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-27T23:28:21.720408+00:00
-- url     : https://prove2.me/submissions/4c7ed60a-5e56-43f3-af4d-49c5c2d9ca5a

-- Generated proof for MIPStarRE.QPBT.SubLineWitness.exists_avgOver_X_eq_mixture.
import Definitions.hex_34.hex_ec.Def_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_2e.hex_d7.Def_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_b8.hex_85.Def_LIDT_MIPStarRE_LDT_Basic_Distribution
import Definitions.hex_20.hex_c0.Def_LIDT_MIPStarRE_LDT_Basic_DistributionAvg
import Definitions.hex_b0.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_LinePolynomials
import Definitions.hex_3e.hex_8c.Def_LIDT_MIPStarRE_LDT_Basic_LowDegreePolynomial
import Definitions.hex_17.hex_1a.Def_LIDT_MIPStarRE_LDT_Basic_OpFamily
import Definitions.hex_a3.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_ParametersBase
import Definitions.hex_15.hex_b4.Def_LIDT_MIPStarRE_LDT_Basic_ParametersFiniteAnswers
import Definitions.hex_54.hex_25.Def_LIDT_MIPStarRE_LDT_Basic_QuantumState
import Definitions.hex_b4.hex_4e.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_Defs
import Definitions.hex_73.hex_c7.Def_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Defs_Core
import Definitions.hex_a4.hex_6f.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Core
import Definitions.hex_ff.hex_c2.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Defs
import Definitions.hex_d2.hex_59.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Families
import Definitions.hex_15.hex_1b.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Interpolation
import Definitions.hex_42.hex_fd.Def_LIDT_MIPStarRE_LDT_Tactic_AvgCongr
import Definitions.hex_8a.hex_1f.Def_LIDT_MIPStarRE_LDT_Test_StrategyCore
import Definitions.hex_60.hex_a0.Def_QPBT_QPBT_Algebra_FieldBasis
import Definitions.hex_47.hex_17.Def_QPBT_QPBT_Combining_Defs
import Definitions.hex_b9.hex_d1.Def_QPBT_QPBT_Combining_DirectLowDegree_Geometry
import Definitions.hex_1c.hex_af.Def_QPBT_QPBT_Combining_Witnesses
import Definitions.hex_6b.hex_c7.Def_QPBT_QPBT_Games_DistributionAux
import Definitions.hex_d3.hex_49.Def_QPBT_QPBT_Games_Sandwich_Support
import Definitions.hex_30.hex_0b.Def_QPBT_QPBT_Observables_LineDefs
import Definitions.hex_16.hex_4a.Def_QPBT_QPBT_Test_PauliBasisTest
import Mathlib
import Mathlib.Analysis.MeanInequalitiesPow
import Theorems.hex_a3.hex_15.Thm_MIPStarRE_QPBT_Distribution_prod_map_right
import Theorems.hex_43.hex_2f.Thm_MIPStarRE_QPBT_avgOver_bind

namespace LIDT.MIPStarRE.LDT
end LIDT.MIPStarRE.LDT
namespace LIDT.MIPStarRE.Quantum
end LIDT.MIPStarRE.Quantum
namespace MIPStarRE.QPBT
end MIPStarRE.QPBT
namespace MIPStarRE.QPBT.DistanceCalculus
end MIPStarRE.QPBT.DistanceCalculus

/-!
# Sub-line averages of the Z-point overlap

The Z-point overlap of the paired-line measurement depends on the two source
lines and the Z block of the sampled extended point. The separate projected-point
mixture properties of the directly indexed sub-line law identify each one-point
marginal as a mixture of restricted product laws. Both marginal averaging
identities are recorded here. Regrouping line answers by their evaluations
then transfers the Z-overlap deficit from
`MIPStarRE.QPBT.Combining.ZEvalDeficit` to this law.

The Z-overlap estimates hold for arbitrary opposite placements, with separate
first-player specializations. The concrete X-overlap deficit instead uses the
exact X marginal of the X-Z-X sandwich and is proved in
`MIPStarRE.QPBT.Combining.Lines.ConcreteXDeficit`.

## References

The Z estimates support blueprint `lem:claim-17-3-re-direct`, alongside the
source `lem:claim-17-3`, paper
`references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:1204-1239`.
The separate marginal identities encode the analogue of Property 2 of
`lem:qld-sublines` for the directly indexed law; source-distribution transport
remains separate.
-/



open scoped BigOperators

open MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT LIDT.MIPStarRE.Quantum MIPStarRE.QPBT.DistanceCalculus



/-! ## Regrouping the line answers by their evaluations -/

theorem solution (P : _root_.MIPStarRE.QPBT.AdmissibleParams)
    (sublines : _root_.MIPStarRE.QPBT.SubLineWitness P)
    (F : (_root_.MIPStarRE.QPBT.LineDesc P.toLdParams × _root_.MIPStarRE.QPBT.LineDesc P.toLdParams) ×
      (Fin P.m → _root_.MIPStarRE.QPBT.PauliScalar P) → ℝ) :
    ∃ components : _root_.LIDT.MIPStarRE.LDT.Distribution (_root_.MIPStarRE.QPBT.SubLineComponent P), components.IsProbability ∧
      _root_.LIDT.MIPStarRE.LDT.avgOver sublines.D (fun sample =>
          _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.DirectScalarQ P.extendedDirectLd))
            (fun t => F (sample.2, _root_.MIPStarRE.QPBT.projX (_root_.MIPStarRE.QPBT.directPointToPauli P
              (sample.1.base + t • sample.1.direction))))) =
        _root_.LIDT.MIPStarRE.LDT.avgOver components (fun c =>
          _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.MIPStarRE.QPBT.Distribution.prod (_root_.MIPStarRE.QPBT.restrictedLinePointDist P c.1 c.2.1)
              (_root_.MIPStarRE.QPBT.restrictedLinePointDist P c.1 c.2.2))
            (fun w => F ((w.1.1, w.2.1), w.1.2))) := by
  obtain ⟨components, hcomp, hX, -⟩ := sublines.source_mixture
  refine ⟨components, hcomp, ?_⟩
  have h1 : _root_.LIDT.MIPStarRE.LDT.avgOver sublines.D (fun sample =>
      _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.DirectScalarQ P.extendedDirectLd))
        (fun t => F (sample.2, _root_.MIPStarRE.QPBT.projX (_root_.MIPStarRE.QPBT.directPointToPauli P
          (sample.1.base + t • sample.1.direction))))) =
      _root_.LIDT.MIPStarRE.LDT.avgOver ((_root_.MIPStarRE.QPBT.subLinePointDist P sublines.D).map _root_.MIPStarRE.QPBT.subLineXProjection) F := by
    rw [_root_.LIDT.MIPStarRE.LDT.Distribution.avgOver_map, _root_.MIPStarRE.QPBT.subLinePointDist, _root_.LIDT.MIPStarRE.LDT.Distribution.avgOver_map,
      _root_.MIPStarRE.QPBT.SandwichProduct.avgOver_distribution_prod]
    rfl
  rw [h1, hX, _root_.MIPStarRE.QPBT.avgOver_bind]
  refine _root_.LIDT.MIPStarRE.LDT.avgOver_congr _ _ _ fun c => ?_
  rw [_root_.MIPStarRE.QPBT.subLineXComponentDist, _root_.LIDT.MIPStarRE.LDT.Distribution.avgOver_map, _root_.MIPStarRE.QPBT.Distribution.prod_map_right,
    _root_.LIDT.MIPStarRE.LDT.Distribution.avgOver_map]
