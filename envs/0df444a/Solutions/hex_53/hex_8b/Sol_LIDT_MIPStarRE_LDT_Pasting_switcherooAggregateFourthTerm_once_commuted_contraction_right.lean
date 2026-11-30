-- Prove2me | solution 1 for LIDT.MIPStarRE.LDT.Pasting.switcherooAggregateFourthTerm_once_commuted_contraction_right
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-27T17:03:35.841763+00:00
-- url     : https://prove2.me/submissions/f75196d2-3be5-4584-8336-7b6b0aa596ba

-- Generated proof for MIPStarRE.LDT.Pasting.switcherooAggregateFourthTerm_once_commuted_contraction_right.
import Definitions.hex_34.hex_ec.Def_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_2e.hex_d7.Def_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_b8.hex_85.Def_LIDT_MIPStarRE_LDT_Basic_Distribution
import Definitions.hex_20.hex_c0.Def_LIDT_MIPStarRE_LDT_Basic_DistributionAvg
import Definitions.hex_6a.hex_59.Def_LIDT_MIPStarRE_LDT_Basic_DistributionUniformSums
import Definitions.hex_aa.hex_44.Def_LIDT_MIPStarRE_LDT_Basic_LinePolynomialEmbedding
import Definitions.hex_b0.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_LinePolynomials
import Definitions.hex_3e.hex_8c.Def_LIDT_MIPStarRE_LDT_Basic_LowDegreePolynomial
import Definitions.hex_1c.hex_cc.Def_LIDT_MIPStarRE_LDT_Basic_MeasurementLift
import Definitions.hex_17.hex_1a.Def_LIDT_MIPStarRE_LDT_Basic_OpFamily
import Definitions.hex_eb.hex_96.Def_LIDT_MIPStarRE_LDT_Basic_OperatorExpectations
import Definitions.hex_0a.hex_11.Def_LIDT_MIPStarRE_LDT_Basic_PMFAverages
import Definitions.hex_9b.hex_cc.Def_LIDT_MIPStarRE_LDT_Basic_PMFUniformAverages
import Definitions.hex_a3.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_ParametersBase
import Definitions.hex_15.hex_b4.Def_LIDT_MIPStarRE_LDT_Basic_ParametersFiniteAnswers
import Definitions.hex_54.hex_25.Def_LIDT_MIPStarRE_LDT_Basic_QuantumState
import Definitions.hex_ea.hex_1a.Def_LIDT_MIPStarRE_LDT_Basic_SubMeasurementCore
import Definitions.hex_ed.hex_07.Def_LIDT_MIPStarRE_LDT_Basic_SubMeasurementFamilies
import Definitions.hex_d1.hex_86.Def_LIDT_MIPStarRE_LDT_Basic_TensorPlacement
import Definitions.hex_fb.hex_39.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_Approximation
import Definitions.hex_b4.hex_4e.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_Defs
import Definitions.hex_69.hex_59.Def_LIDT_MIPStarRE_LDT_Commutativity_Defs_Core
import Definitions.hex_49.hex_44.Def_LIDT_MIPStarRE_LDT_Commutativity_Defs_Normalization
import Definitions.hex_c3.hex_27.Def_LIDT_MIPStarRE_LDT_Commutativity_Defs_Stability
import Definitions.hex_0a.hex_2c.Def_LIDT_MIPStarRE_LDT_Commutativity_Scaffold_Core
import Definitions.hex_73.hex_c7.Def_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Defs_Core
import Definitions.hex_a4.hex_6f.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Core
import Definitions.hex_17.hex_b4.Def_LIDT_MIPStarRE_LDT_MainInductionStep_Defs
import Definitions.hex_ff.hex_c2.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Defs
import Definitions.hex_d2.hex_59.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Families
import Definitions.hex_15.hex_1b.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Interpolation
import Definitions.hex_d1.hex_c8.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Tuples
import Definitions.hex_34.hex_bf.Def_LIDT_MIPStarRE_LDT_Pasting_Sandwich_GHatSandwich
import Definitions.hex_55.hex_91.Def_LIDT_MIPStarRE_LDT_Pasting_Sandwich_PastedFamilies
import Definitions.hex_a5.hex_68.Def_LIDT_MIPStarRE_LDT_Pasting_Sandwich_Switcheroo
import Definitions.hex_2c.hex_b4.Def_LIDT_MIPStarRE_LDT_Pasting_Statements
import Definitions.hex_06.hex_35.Def_LIDT_MIPStarRE_LDT_Pasting_SwitcherooContraction_Split
import Definitions.hex_9f.hex_99.Def_LIDT_MIPStarRE_LDT_Pasting_SwitcherooSetup_Centers
import Definitions.hex_fb.hex_65.Def_LIDT_MIPStarRE_LDT_Pasting_SwitcherooSetup_Terms
import Definitions.hex_a8.hex_86.Def_LIDT_MIPStarRE_LDT_Preliminaries_BipartiteSelfConsistency_Completion
import Definitions.hex_63.hex_90.Def_LIDT_MIPStarRE_LDT_Preliminaries_BipartiteSelfConsistency_Core
import Definitions.hex_3a.hex_a8.Def_LIDT_MIPStarRE_LDT_Preliminaries_BipartiteSelfConsistency_Local
import Definitions.hex_42.hex_ac.Def_LIDT_MIPStarRE_LDT_Preliminaries_ComparisonCore
import Definitions.hex_17.hex_74.Def_LIDT_MIPStarRE_LDT_Preliminaries_Defs
import Definitions.hex_bd.hex_d1.Def_LIDT_MIPStarRE_LDT_Preliminaries_DistanceBounds
import Definitions.hex_6b.hex_95.Def_LIDT_MIPStarRE_LDT_Preliminaries_SelfConsistency_Extensions
import Definitions.hex_fc.hex_e5.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichMain_Completeness
import Definitions.hex_b3.hex_e5.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichPrep_ApproxDelta
import Definitions.hex_ad.hex_e7.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichPrep_Core
import Definitions.hex_21.hex_d5.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichPrep_InnerProduct
import Definitions.hex_37.hex_a2.Def_LIDT_MIPStarRE_LDT_Tactic_QuantumNonneg
import Definitions.hex_cc.hex_12.Def_LIDT_MIPStarRE_LDT_Test_Defs
import Definitions.hex_8a.hex_1f.Def_LIDT_MIPStarRE_LDT_Test_StrategyCore
import Definitions.hex_35.hex_58.Def_LIDT_MIPStarRE_LDT_Test_StrategyFailures
import Definitions.hex_5d.hex_4e.Def_LIDT_MIPStarRE_LDT_Test_StrategyPolynomialFamilies
import Definitions.hex_94.hex_1c.Def_LIDT_MIPStarRE_LDT_Test_StrategyRole_Algebra
import Definitions.hex_d0.hex_76.Def_LIDT_MIPStarRE_LDT_Test_StrategyRole_Core
import Definitions.hex_f9.hex_2d.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Basic
import Definitions.hex_a0.hex_ba.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_BlockDiagonal
import Definitions.hex_11.hex_64.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_NormalizedTrace
import Definitions.hex_0f.hex_41.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Order
import Definitions.hex_39.hex_05.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_TracePairing
import Definitions.hex_c1.hex_e3.Def_LIDT_MIPStarRE_Quantum_Measurement
import Mathlib
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Theorems.hex_b2.hex_29.Thm_LIDT_MIPStarRE_LDT_Pasting_projSubMeas_sandwich_sum_le_one
import Theorems.hex_d0.hex_13.Thm_LIDT_MIPStarRE_LDT_Pasting_switcherooAggregateFourthTermX_sum

open scoped _root_.Matrix

namespace LIDT.MIPStarRE.LDT.Pasting
end LIDT.MIPStarRE.LDT.Pasting
namespace LIDT.MIPStarRE.LDT.Preliminaries
end LIDT.MIPStarRE.LDT.Preliminaries

namespace LIDT

/- Source helpers from MIPStarRE/LDT/Pasting/SwitcherooSetup/Infrastructure.lean. -/
/-!
# Section 12 pasting: switcheroo infrastructure

Initial switcheroo infrastructure and aggregate expansion helpers.
-/

@[expose] public section

namespace MIPStarRE.LDT.Pasting

open MIPStarRE.LDT
open MIPStarRE.LDT.ExpansionHypercubeGraph
open MIPStarRE.LDT.CommutativityPoints
open scoped BigOperators MatrixOrder _root_.Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Switcheroo infrastructure -/











/-- The total operator of a projective submeasurement is idempotent. -/
lemma projSubMeas_total_sq
    {Outcome : Type*} [Fintype Outcome]
    (P : ProjSubMeas Outcome ι) :
    P.toSubMeas.total * P.toSubMeas.total = P.toSubMeas.total := by
  simpa using MIPStarRE.LDT.Preliminaries.projSubMeas_total_proj P



end MIPStarRE.LDT.Pasting

end

/- Source helpers from MIPStarRE/LDT/Pasting/SwitcherooContraction/Split.lean. -/
/-!
# Section 12 pasting: switcheroo split contraction

The split-form contraction and first mixed-term transfer.
-/

@[expose] public section

namespace MIPStarRE.LDT.Pasting

open MIPStarRE.LDT
open MIPStarRE.LDT.ExpansionHypercubeGraph
open MIPStarRE.LDT.CommutativityPoints
open scoped BigOperators MatrixOrder _root_.Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Shared switcheroo contraction helper definitions -/



/-- The complete-part total operator is Hermitian. -/
lemma switcherooCompletePartTotal_hermitian
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι)
    (q : SlicePairQuestion params) :
    ((completePartSubMeas params family q.1).total)ᴴ =
      (completePartSubMeas params family q.1).total :=
  (Matrix.nonneg_iff_posSemidef.mp
    (SubMeas.total_nonneg (completePartSubMeas params family q.1))).isHermitian.eq

/-- The complete-part total operator is idempotent. -/
lemma switcherooCompletePartTotal_sq
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι)
    (q : SlicePairQuestion params) :
    (completePartSubMeas params family q.1).total *
        (completePartSubMeas params family q.1).total =
      (completePartSubMeas params family q.1).total := by
  simpa [completePartSubMeas, postprocess_total] using
    projSubMeas_total_sq (family.meas q.1)

/-- The complete-part total operator is bounded by the identity. -/
lemma switcherooCompletePartTotal_le_one
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι)
    (q : SlicePairQuestion params) :
    (completePartSubMeas params family q.1).total ≤ 1 :=
  (completePartSubMeas params family q.1).total_le_one

/-- Every outcome of the external projective family is Hermitian. -/
lemma switcherooMeasuredOutcome_hermitian
    {Outcome : Type*} [Fintype Outcome]
    (params : Parameters) [FieldModel params.q]
    (M : IdxProjSubMeas (Fq params) Outcome ι)
    (q : SlicePairQuestion params)
    (o : Outcome) :
    ((M q.2).outcome o)ᴴ = (M q.2).outcome o :=
  (Matrix.nonneg_iff_posSemidef.mp ((M q.2).outcome_pos o)).isHermitian.eq

/-- Every slice outcome of the completed family is Hermitian. -/
lemma switcherooSliceOutcome_hermitian
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι)
    (q : SlicePairQuestion params)
    (g : Polynomial params) :
    ((family.meas q.1).outcome g)ᴴ = (family.meas q.1).outcome g :=
  (Matrix.nonneg_iff_posSemidef.mp ((family.meas q.1).outcome_pos g)).isHermitian.eq

/-- The shared `X_g` sandwich family is Hermitian pointwise. -/
lemma switcherooAggregateFourthTermX_hermitian
    {Outcome : Type*} [Fintype Outcome]
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι)
    (M : IdxProjSubMeas (Fq params) Outcome ι)
    (q : SlicePairQuestion params)
    (g : Polynomial params) :
    (switcherooAggregateFourthTermX params family M q g)ᴴ =
      switcherooAggregateFourthTermX params family M q g := by
  unfold switcherooAggregateFourthTermX
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl ?_
  intro o _
  simp [Matrix.conjTranspose_mul, switcherooMeasuredOutcome_hermitian params M q o,
    switcherooSliceOutcome_hermitian params family q g, mul_assoc]

/-- The shared `X_g` sandwich family is positive semidefinite pointwise. -/
lemma switcherooAggregateFourthTermX_nonneg
    {Outcome : Type*} [Fintype Outcome]
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι)
    (M : IdxProjSubMeas (Fq params) Outcome ι)
    (q : SlicePairQuestion params)
    (g : Polynomial params) :
    0 ≤ switcherooAggregateFourthTermX params family M q g := by
  unfold switcherooAggregateFourthTermX
  refine Finset.sum_nonneg ?_
  intro o _
  exact IsSelfAdjoint.conjugate_nonneg ((family.meas q.1).outcome_pos g)
    (switcherooMeasuredOutcome_hermitian params M q o)

/-- The shared `X_g` sandwich family is bounded by the identity pointwise. -/
lemma switcherooAggregateFourthTermX_le_one
    {Outcome : Type*} [Fintype Outcome]
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι)
    (M : IdxProjSubMeas (Fq params) Outcome ι)
    (q : SlicePairQuestion params)
    (g : Polynomial params) :
    switcherooAggregateFourthTermX params family M q g ≤ 1 :=
  projSubMeas_sandwich_sum_le_one (M q.2) ((family.meas q.1).outcome g)
    ((family.meas q.1).outcome_le_one g)

/-- The shared `X_g` sandwich family satisfies `X_g^2 ≤ X_g`. -/
lemma switcherooAggregateFourthTermX_sq_le
    {Outcome : Type*} [Fintype Outcome]
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι)
    (M : IdxProjSubMeas (Fq params) Outcome ι)
    (q : SlicePairQuestion params)
    (g : Polynomial params) :
    switcherooAggregateFourthTermX params family M q g *
        switcherooAggregateFourthTermX params family M q g ≤
      switcherooAggregateFourthTermX params family M q g :=
  MIPStarRE.Quantum.sq_le_self
    (switcherooAggregateFourthTermX_nonneg params family M q g)
    (switcherooAggregateFourthTermX_le_one params family M q g)



/-- The middle sandwich sum used in the contraction bounds is a contraction. -/
lemma switcherooAggregateFourthTerm_middle_sum_le_one
    {Outcome : Type*} [Fintype Outcome]
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι)
    (M : IdxProjSubMeas (Fq params) Outcome ι)
    (q : SlicePairQuestion params) :
    ∑ o : Outcome,
        (M q.2).outcome o * (completePartSubMeas params family q.1).total * (M q.2).outcome o ≤ 1 :=
  projSubMeas_sandwich_sum_le_one (M q.2) ((completePartSubMeas params family q.1).total)
    (switcherooCompletePartTotal_le_one params family q)









end MIPStarRE.LDT.Pasting

end

end LIDT

open LIDT
/-!
# Section 12 pasting: switcheroo commuted contraction

The once-commuted contraction steps and the split-by-`g` rewrite.
-/

@[expose] public section

open LIDT.MIPStarRE.LDT.Pasting

open MIPStarRE.LDT
open MIPStarRE.LDT.ExpansionHypercubeGraph
open MIPStarRE.LDT.CommutativityPoints
open scoped BigOperators MatrixOrder _root_.Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem solution
    {Outcome : Type*} [Fintype Outcome]
    (params : _root_.LIDT.MIPStarRE.LDT.Parameters) [_root_.LIDT.MIPStarRE.LDT.FieldModel params.q]
    (family : _root_.LIDT.MIPStarRE.LDT.IdxPolyFamily params ι)
    (M : _root_.LIDT.MIPStarRE.LDT.IdxProjSubMeas (_root_.LIDT.MIPStarRE.LDT.Fq params) Outcome ι)
    (q : _root_.LIDT.MIPStarRE.LDT.Pasting.SlicePairQuestion params) :
    (∑ g : _root_.LIDT.MIPStarRE.LDT.Polynomial params,
        (∑ o : Outcome,
            _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι)
              ((_root_.LIDT.MIPStarRE.LDT.Pasting.completePartSubMeas params family q.1).total *
                (M q.2).outcome o *
                (family.meas q.1).outcome g *
                (M q.2).outcome o))ᴴ *
          (∑ o : Outcome,
            _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι)
              ((_root_.LIDT.MIPStarRE.LDT.Pasting.completePartSubMeas params family q.1).total *
                (M q.2).outcome o *
                (family.meas q.1).outcome g *
                (M q.2).outcome o))) ≤ 1 := by
  let G : _root_.LIDT.MIPStarRE.Quantum.Op ι := (_root_.LIDT.MIPStarRE.LDT.Pasting.completePartSubMeas params family q.1).total
  let Gq : _root_.LIDT.MIPStarRE.LDT.Polynomial params → _root_.LIDT.MIPStarRE.Quantum.Op ι := (family.meas q.1).outcome
  let Mo : Outcome → _root_.LIDT.MIPStarRE.Quantum.Op ι := (M q.2).outcome
  let X : _root_.LIDT.MIPStarRE.LDT.Polynomial params → _root_.LIDT.MIPStarRE.Quantum.Op ι :=
    _root_.LIDT.MIPStarRE.LDT.Pasting.switcherooAggregateFourthTermX params family M q
  have hGherm : Gᴴ = G := by
    simpa [G] using _root_.LIDT.MIPStarRE.LDT.Pasting.switcherooCompletePartTotal_hermitian params family q
  have hGsq : G * G = G := by
    simpa [G] using _root_.LIDT.MIPStarRE.LDT.Pasting.switcherooCompletePartTotal_sq params family q
  have hGle : G ≤ 1 := by
    simpa [G] using _root_.LIDT.MIPStarRE.LDT.Pasting.switcherooCompletePartTotal_le_one params family q
  have hMoherm : ∀ o : Outcome, (Mo o)ᴴ = Mo o := by
    intro o
    simpa [Mo] using _root_.LIDT.MIPStarRE.LDT.Pasting.switcherooMeasuredOutcome_hermitian params M q o
  have hGqherm : ∀ g : _root_.LIDT.MIPStarRE.LDT.Polynomial params, (Gq g)ᴴ = Gq g := by
    intro g
    simpa [Gq] using _root_.LIDT.MIPStarRE.LDT.Pasting.switcherooSliceOutcome_hermitian params family q g
  have hXherm : ∀ g : _root_.LIDT.MIPStarRE.LDT.Polynomial params, (X g)ᴴ = X g := by
    intro g
    simpa [X] using _root_.LIDT.MIPStarRE.LDT.Pasting.switcherooAggregateFourthTermX_hermitian params family M q g
  have hXnonneg : ∀ g : _root_.LIDT.MIPStarRE.LDT.Polynomial params, 0 ≤ X g := by
    intro g
    simpa [X] using _root_.LIDT.MIPStarRE.LDT.Pasting.switcherooAggregateFourthTermX_nonneg params family M q g
  have hXle : ∀ g : _root_.LIDT.MIPStarRE.LDT.Polynomial params, X g ≤ 1 := by
    intro g
    simpa [X] using _root_.LIDT.MIPStarRE.LDT.Pasting.switcherooAggregateFourthTermX_le_one params family M q g
  have hXsq_le : ∀ g : _root_.LIDT.MIPStarRE.LDT.Polynomial params, X g * X g ≤ X g := by
    intro g
    simpa [X] using _root_.LIDT.MIPStarRE.LDT.Pasting.switcherooAggregateFourthTermX_sq_le params family M q g
  have hsumX : ∑ g : _root_.LIDT.MIPStarRE.LDT.Polynomial params, X g = ∑ o : Outcome, Mo o * G * Mo o := by
    simpa [X, G, Mo] using _root_.LIDT.MIPStarRE.LDT.Pasting.switcherooAggregateFourthTermX_sum params family M q
  have hmid_le : ∑ o : Outcome, Mo o * G * Mo o ≤ 1 := by
    simpa [G, Mo] using _root_.LIDT.MIPStarRE.LDT.Pasting.switcherooAggregateFourthTerm_middle_sum_le_one params family M q
  have hsingle :
      ∀ g : _root_.LIDT.MIPStarRE.LDT.Polynomial params,
        (∑ o : Outcome,
            _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι)
              (G * Mo o * Gq g * Mo o))ᴴ *
          (∑ o : Outcome,
            _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι)
              (G * Mo o * Gq g * Mo o)) ≤
            _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (X g) := by
    intro g
    calc
      (∑ o : Outcome, _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (G * Mo o * Gq g * Mo o))ᴴ *
          (∑ o : Outcome, _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (G * Mo o * Gq g * Mo o))
        = _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (X g * G * X g) := by
            rw [_root_.LIDT.MIPStarRE.LDT.leftTensor_finset_sum (ι₂ := ι) Finset.univ
              (fun o : Outcome => G * Mo o * Gq g * Mo o)]
            calc
              (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (∑ o : Outcome, G * Mo o * Gq g * Mo o))ᴴ *
                  _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (∑ o : Outcome, G * Mo o * Gq g * Mo o)
                = _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) ((∑ o : Outcome, G * Mo o * Gq g * Mo o)ᴴ) *
                    _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (∑ o : Outcome, G * Mo o * Gq g * Mo o) := by
                      congr 2
                      simpa [_root_.LIDT.MIPStarRE.LDT.leftTensor, _root_.LIDT.MIPStarRE.LDT.opTensor] using
                        (_root_.LIDT.MIPStarRE.LDT.conjTranspose_opTensor
                          (∑ o : Outcome, G * Mo o * Gq g * Mo o)
                          (1 : _root_.LIDT.MIPStarRE.Quantum.Op ι))
              _ = _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι)
                    (((∑ o : Outcome, G * Mo o * Gq g * Mo o)ᴴ) *
                      (∑ o : Outcome, G * Mo o * Gq g * Mo o)) := by
                      rw [_root_.LIDT.MIPStarRE.LDT.leftTensor_mul_leftTensor]
              _ = _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (X g * G * X g) := by
                      congr 1
                      rw [show (∑ o : Outcome, G * Mo o * Gq g * Mo o) = G * X g by
                        simpa [X, _root_.LIDT.MIPStarRE.LDT.Pasting.switcherooAggregateFourthTermX, mul_assoc] using
                          (Finset.mul_sum (s := Finset.univ) (a := G)
                            (f := fun o : Outcome => Mo o * Gq g * Mo o)).symm]
                      calc
                        (G * X g)ᴴ * (G * X g)
                          = (X g * G) * (G * X g) := by
                              simp [Matrix.conjTranspose_mul, hGherm, hXherm g]
                        _ = X g * (G * G) * X g := by simp [mul_assoc]
                        _ = X g * G * X g := by rw [hGsq]
      _ ≤ _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (X g * X g) := by
            simpa [_root_.LIDT.MIPStarRE.LDT.leftTensor, _root_.LIDT.MIPStarRE.LDT.opTensor, mul_assoc] using
              (_root_.LIDT.MIPStarRE.LDT.opTensor_mono_left (ι₂ := ι) (B := (1 : _root_.LIDT.MIPStarRE.Quantum.Op ι))
                (IsSelfAdjoint.conjugate_le_conjugate hGle (hXherm g))
                (show (0 : _root_.LIDT.MIPStarRE.Quantum.Op ι) ≤ 1 by exact zero_le_one))
      _ ≤ _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (X g) := by
            simpa [_root_.LIDT.MIPStarRE.LDT.leftTensor, _root_.LIDT.MIPStarRE.LDT.opTensor] using
              (_root_.LIDT.MIPStarRE.LDT.opTensor_mono_left (ι₂ := ι) (B := (1 : _root_.LIDT.MIPStarRE.Quantum.Op ι))
                (hXsq_le g) (show (0 : _root_.LIDT.MIPStarRE.Quantum.Op ι) ≤ 1 by exact zero_le_one))
  calc
    (∑ g : _root_.LIDT.MIPStarRE.LDT.Polynomial params,
        (∑ o : Outcome,
            _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι)
              ((_root_.LIDT.MIPStarRE.LDT.Pasting.completePartSubMeas params family q.1).total *
                (M q.2).outcome o *
                (family.meas q.1).outcome g *
                (M q.2).outcome o))ᴴ *
          (∑ o : Outcome,
            _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι)
              ((_root_.LIDT.MIPStarRE.LDT.Pasting.completePartSubMeas params family q.1).total *
                (M q.2).outcome o *
                (family.meas q.1).outcome g *
                (M q.2).outcome o)))
      ≤ ∑ g : _root_.LIDT.MIPStarRE.LDT.Polynomial params, _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (X g) := by
          refine Finset.sum_le_sum ?_
          intro g _
          simpa [G, Gq, Mo] using hsingle g
    _ = _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (∑ g : _root_.LIDT.MIPStarRE.LDT.Polynomial params, X g) := by
          rw [_root_.LIDT.MIPStarRE.LDT.leftTensor_finset_sum (ι₂ := ι) Finset.univ (fun g : _root_.LIDT.MIPStarRE.LDT.Polynomial params => X g)]
    _ ≤ 1 := by
          calc
            _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (∑ g : _root_.LIDT.MIPStarRE.LDT.Polynomial params, X g)
              = _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (∑ o : Outcome, Mo o * G * Mo o) := by rw [hsumX]
            _ ≤ _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (1 : _root_.LIDT.MIPStarRE.Quantum.Op ι) := by
                simpa [_root_.LIDT.MIPStarRE.LDT.leftTensor, _root_.LIDT.MIPStarRE.LDT.opTensor] using
                  (_root_.LIDT.MIPStarRE.LDT.opTensor_mono_left (ι₂ := ι) (B := (1 : _root_.LIDT.MIPStarRE.Quantum.Op ι))
                    hmid_le (show (0 : _root_.LIDT.MIPStarRE.Quantum.Op ι) ≤ 1 by exact zero_le_one))
            _ = 1 := by simp [_root_.LIDT.MIPStarRE.LDT.leftTensor]
