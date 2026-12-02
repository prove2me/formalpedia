-- Prove2me | solution 1 for Formalism.L2.Col.mtw_sqAct_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:44:37.915897+00:00
-- url     : https://prove2.me/submissions/1c011cc5-63d6-444b-a088-20342510e769

import Mathlib
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_0f.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_IncludeInjective
import Definitions.hex_33.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_AlgDualCore
import Definitions.hex_34.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinBranching_ExtremalFactsProofA
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_da.hex_52.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AlgWtDualUniq
import Definitions.hex_47.hex_41.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AlgWtHwUnq
import Definitions.hex_18.hex_d1.Def_Formalism_LocalToGlobal_Columns_MtAdWt
import Theorems.hex_39.hex_2e.Thm_Formalism_L2_Col_mtw_sqAct_mul
import Theorems.hex_8c.hex_cf.Thm_PI_WGB_extremalFacts_proof_A


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
namespace Formalism.L2.Col
theorem _root_.solution (mu : DomWeight n) (B : GL (Fin n) ℂ) (hB : (B : Matrix (Fin n) (Fin n) ℂ).BlockTriangular id) :
    sqAct ℂ n mu B (extremal ℂ n mu) = (∏ i, (B : Matrix (Fin n) (Fin n) ℂ) i i ^ mu.w i) • extremal ℂ n mu := by
  have hdet : (B : Matrix (Fin n) (Fin n) ℂ).det = ∏ i, (B : Matrix (Fin n) (Fin n) ℂ) i i :=
    Matrix.det_of_isUpperTriangular hB
  have hne0 : (B : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact (Matrix.GeneralLinearGroup.det B).ne_zero
  have hne : ∀ i, (B : Matrix (Fin n) (Fin n) ℂ) i i ≠ 0 := by
    rw [hdet] at hne0
    exact fun i => (Finset.prod_ne_zero_iff.1 hne0) i (Finset.mem_univ i)
  set t : Fin n → ℂˣ := fun i => Units.mk0 _ (hne i) with ht
  set U : GL (Fin n) ℂ := (diagGL ℂ n t)⁻¹ * B with hU
  have hBU : B = diagGL ℂ n t * U := by rw [hU, mul_inv_cancel_left]
  have hUe : ∀ i j, (U : Matrix (Fin n) (Fin n) ℂ) i j = ((t i)⁻¹ : ℂˣ) * (B : Matrix (Fin n) (Fin n) ℂ) i j := by
    intro i j
    have : ((diagGL ℂ n t)⁻¹ : GL (Fin n) ℂ).val = Matrix.diagonal fun a => (((t a)⁻¹ : ℂˣ) : ℂ) := rfl
    rw [hU, Units.val_mul, this, Matrix.diagonal_mul]
  have hF := PI.WGB.extremalFacts_proof_A n mu
  conv_lhs => rw [hBU]
  rw [mtw_sqAct_mul, hF.1 U (fun i j hij => by rw [hUe, hB hij, mul_zero])
    (fun i => by rw [hUe, ht, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ (hne i)]), hF.2.1 t]
  congr 1
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Units.val_zpow_eq_zpow_val, ht, Units.val_mk0]
end Formalism.L2.Col
