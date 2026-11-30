-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.OrdSplit.eq_of_le_of_hasColen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:52:56.260174+00:00
-- url     : https://prove2.me/submissions/60dc7025-f4a6-4410-afa2-ef4bd975a3bd

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Definitions.hex_e0.hex_c0.Def_ReciprocityTheory_DualLattices_IsUnitDetOfSpanEq
import Definitions.hex_b0.hex_0c.Def_ReciprocityTheory_DualLattices_FourierMapSmulLambdaWeight
import Definitions.hex_3f.hex_a8.Def_ReciprocityTheory_DualLattices_VIntCastLtOneOfDvd
import Definitions.hex_d1.hex_c5.Def_ReciprocityTheory_DualLattices_PrimeHopfOrderOfAddEquiv
import Definitions.hex_96.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsAddCharactersStatement
import Definitions.hex_05.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TensorProductHopfOrdersStatement
import Definitions.hex_ce.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_OrderPSquaredExtremalColength
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.OrdSplit
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {N : Type} [AddCommGroup N] [Fintype N] [DecidableEq N]
namespace GlobalTheory.CompanionTheory.Ar.GR.OrdSplit
theorem _root_.solution {v : Valuation C NNReal} (hv : v.Integers R) {X : Type} [Fintype X]
    [DecidableEq X] {L M : Submodule R (X → C)} (hLM : L ≤ M) {c : NNReal} (hc : c ≠ 0)
    (hL : HasColen R v L c) (hM : HasColen R v M c) : L = M := by
  obtain ⟨P, rfl, hP⟩ := hL
  obtain ⟨Q, rfl, hQ⟩ := hM
  have hcol : ∀ j, ∃ a : X → R, ∑ i, a i • (fun x => Q x i) = fun x => P x j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun R).1 (hLM (Submodule.subset_span ⟨j, rfl⟩))
  choose a ha using hcol
  let A : Matrix X X R := Matrix.of fun i j => a j i
  have e1 : P = Q * A.map (algebraMap R C) := by
    ext x j
    rw [← congrFun (ha j) x]
    simp [Matrix.mul_apply, Matrix.map_apply, Finset.sum_apply, Algebra.smul_def, mul_comm, A]
  have hdet : v (algebraMap R C A.det) = 1 := by
    have h1 : P.det = Q.det * algebraMap R C A.det := by
      rw [e1, Matrix.det_mul]
      congr 1
      exact ((algebraMap R C).map_det A).symm
    have h2 := congrArg v h1
    rw [map_mul, hP, hQ] at h2
    exact (mul_left_cancel₀ hc (by rw [_root_.mul_one]; exact h2)).symm
  have hu : IsUnit A.det := by
    refine hv.isUnit_of_one ?_ hdet
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0, map_zero] at hdet
    exact zero_ne_one hdet
  have e2 : Q = P * (A⁻¹).map (algebraMap R C) := by
    rw [e1, Matrix.mul_assoc, ← Matrix.map_mul, Matrix.mul_nonsing_inv A hu,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  refine le_antisymm hLM ?_
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have h3 : (fun x => Q x j) = ∑ i, (A⁻¹ i j) • (fun x => P x i) := by
    funext x
    rw [e2]
    simp [Matrix.mul_apply, Finset.sum_apply, Algebra.smul_def, mul_comm]
  show (fun x => Q x j) ∈ Submodule.span R _
  rw [h3]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end GlobalTheory.CompanionTheory.Ar.GR.OrdSplit
