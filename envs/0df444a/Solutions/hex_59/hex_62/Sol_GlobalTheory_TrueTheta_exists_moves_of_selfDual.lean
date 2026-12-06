-- Prove2me | solution 1 for GlobalTheory.TrueTheta.exists_moves_of_selfDual
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:21:55.427482+00:00
-- url     : https://prove2.me/submissions/a2920fd6-b530-46b6-9d37-c4266d97d94c

import Mathlib
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_5b.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FrameTransport
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorVacuumExactConstantEvenRank
import Definitions.hex_be.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterTrivialAtInertPrimes
import Definitions.hex_f1.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryExtension
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsWeilOfVacuum
import Definitions.hex_9e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddEqOfEven
import Definitions.hex_bd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSqMulGaussianLatticeTranslateEqShifted
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTwoTorsionCMPointAllConjugates
import Definitions.hex_d4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaVacuaConjugatesCmPoints
import Definitions.hex_d3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTaylorCoeffsAlgebraicAtComplexMultiplicatio
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_23.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeries
import Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationCommHeisenbergIntertwiner
import Definitions.hex_0e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaFunctionsAllLevelsClosure
import Definitions.hex_2a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLocalComponentUnitaryMatrix
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_31.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTriv
import Definitions.hex_96.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMovesOfSelfDual
import Theorems.hex_7b.hex_21.Thm_GlobalTheory_IdealIdele_exists_idem
import Theorems.hex_f2.hex_a9.Thm_GlobalTheory_IntAdeleComplete_integral_separated_complete
import Theorems.hex_ea.hex_a7.Thm_GlobalTheory_NormSum_VacMove_inc_int
import Theorems.hex_33.hex_1f.Thm_GlobalTheory_NormSum_VacMove_sgA_mem
import Theorems.hex_e2.hex_b6.Thm_GlobalTheory_NormSum_VacMove_sgA_sgA
import Theorems.hex_e6.hex_56.Thm_GlobalTheory_RepEqAt_repExS
import Theorems.hex_72.hex_1a.Thm_GlobalTheory_TrueTheta_exists_rat
import Theorems.hex_f9.hex_fa.Thm_GlobalTheory_TrueTheta_fin_denom
import Theorems.hex_75.hex_db.Thm_GlobalTheory_VacuumScalar_exists_moves
import Theorems.hex_cb.hex_d0.Thm_GlobalTheory_VacuumScalar_moves_one
import Theorems.hex_c1.hex_c7.Thm_GlobalTheory_VacuumScalar_sd_of_moves
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.TrueTheta
theorem solution : ∀ (D : D7) (N : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)), SD D L → ∃ g : GA D N, Moves D (g : GL (Fin N) (AE D)) L := by
  intro D N L hL
  letI := D.host.cmStar
  obtain ⟨m, hm2, hm⟩ : ∃ m : ℕ, 2 ≤ m ∧ ∀ x ∈ L, ∀ i, (m : AE D) * inc D (x i) ∈ OhE D := by
    obtain ⟨S, hS⟩ := hL.1
    obtain ⟨m, h0, hm⟩ := fin_denom D (fun p : S × Fin N => inc D ((p.1 : Fin N → D.host.E) p.2))
    refine ⟨2 * m, by omega, fun x hx i => ?_⟩
    rw [Nat.cast_mul, mul_assoc]
    refine mul_mem (natCast_mem _ 2) ?_
    rw [← hS] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hm (⟨x, hx⟩, i)
    | zero => simp
    | add x y _ _ hx hy => rw [Pi.add_apply, map_add, mul_add]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [Pi.smul_apply, Algebra.smul_def, map_mul, mul_left_comm]
      exact mul_mem (VacMove.inc_int D a) hx
  obtain ⟨γ, s, hs, h1, -⟩ := GlobalTheory.RepEqAt.repExS D m (by omega) N ⟨L, hL⟩
    ⟨stdL D N, GlobalTheory.VacuumScalar.sd_of_moves (GlobalTheory.VacuumScalar.moves_one D N)⟩
  have hs0 : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hs; omega)
  obtain ⟨hsep, hcpl⟩ := GlobalTheory.IntAdeleComplete.integral_separated_complete D
  obtain ⟨f₀, hf₀, hff₀, ⟨w, hw, hfw⟩, h3⟩ := GlobalTheory.IdealIdele.exists_idem (OhE D) hsep hcpl m (by omega)
  obtain ⟨v, hv, hfv⟩ := h3 s hs0 hs.symm
  have hv' := congrArg (sgA D) hfv
  rw [map_sub, map_one, map_mul, map_natCast] at hv'
  have hff' : sgA D f₀ * sgA D f₀ = sgA D f₀ := by rw [← map_mul, hff₀]
  obtain ⟨e, he, hse, ⟨v₁, hv₁, e1⟩, w₁, hw₁, e2⟩ : ∃ e : AE D, e * e = e ∧ sgA D e = e ∧
      (∃ v ∈ OhE D, e = (s : AE D) * v) ∧ ∃ w ∈ OhE D, 1 - e = (m : AE D) * w := by
    refine ⟨1 - f₀ * sgA D f₀, ?_, ?_, ⟨v + f₀ * sgA D v, add_mem hv (mul_mem hf₀ (VacMove.sgA_mem D hv)), ?_⟩,
      w * sgA D f₀, mul_mem hw (VacMove.sgA_mem D hf₀), ?_⟩
    · linear_combination (sgA D f₀ * sgA D f₀) * hff₀ + f₀ * hff'
    · rw [map_sub, map_one, map_mul, VacMove.sgA_sgA, mul_comm]
    · linear_combination hfv + f₀ * hv'
    · linear_combination sgA D f₀ * hfw
  obtain ⟨γA, hγ⟩ := exists_rat γ
  obtain ⟨M, hM⟩ := GlobalTheory.VacuumScalar.exists_moves (GlobalTheory.VacuumScalar.cutG e he hse γA)⁻¹
  have hMs := GlobalTheory.VacuumScalar.sd_of_moves hM
  have hle : L ≤ M := by
    intro x hx
    rw [hM x]
    intro i
    rw [Subgroup.coe_inv, inv_inv]
    change ((e • ((γA : GL (Fin N) (AE D)) : Matrix (Fin N) (Fin N) (AE D)) + (1 - e) • 1).mulVec _) i ∈ _
    have hγ' : ((γA : GL (Fin N) (AE D)) : Matrix (Fin N) (Fin N) (AE D)) = _ := hγ
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hγ', Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, e2]
    have t1 := (RingHom.map_mulVec (inc D) (γ : Matrix (Fin N) (Fin N) D.host.E) x i).symm
    have t2 := (GlobalTheory.VacuumScalar.moves_one D N _).1 (h1 _ ⟨x, hx, rfl⟩) i
    rw [OneMemClass.coe_one, inv_one, Units.val_one, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, map_mul,
      map_natCast] at t2
    refine add_mem ?_ ?_
    · rw [e1, mul_comm (s : AE D), mul_assoc]
      refine mul_mem hv₁ ?_
      convert t2 using 2
      exact t1
    · rw [mul_comm (m : AE D), mul_assoc]
      exact mul_mem hw₁ (hm x hx i)
  have : L = M := le_antisymm hle fun y hy => (hL.2.2 y).2 fun x hx => (hMs.2.2 y).1 hy x (hle hx)
  exact ⟨_, this ▸ hM⟩
