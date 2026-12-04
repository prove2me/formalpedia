-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.partialFrac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:58:06.106148+00:00
-- url     : https://prove2.me/submissions/086dfaa7-17ae-466f-874b-11940021f58e

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.R
open Finset Polynomial
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution (s t : Finset ℕ) (a b : ℕ → ℝ) (hcard : s.card = t.card + 1) (hinj : Set.InjOn b t) :
    ∃ c0 : ℝ, ∀ T : ℝ, (∀ j ∈ t, T ≠ b j) →
      (∏ i ∈ s, (T - a i)) / (∏ j ∈ t, (T - b j)) =
        T + c0 + ∑ j ∈ t, (∏ i ∈ s, (b j - a i)) / ((∏ m ∈ t.erase j, (b j - b m)) * (T - b j)) := by
  classical
  set Pp : ℝ[X] := ∏ i ∈ s, (X - C (a i)) with hPp
  set Dp : ℝ[X] := ∏ j ∈ t, (X - C (b j)) with hDp
  have hDm : Dp.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hPm : Pp.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hPd : Pp.natDegree = s.card := by
    rw [hPp, natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]; simp
  have hDd : Dp.natDegree = t.card := by
    rw [hDp, natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]; simp
  set q := Pp /ₘ Dp with hq
  set r := Pp %ₘ Dp with hr
  have hdecomp : r + Dp * q = Pp := modByMonic_add_div Pp Dp
  have hqd : q.natDegree = 1 := by rw [hq, natDegree_divByMonic Pp hDm, hPd, hDd, hcard]; omega
  have hq0 : q ≠ 0 := by intro h; rw [h] at hqd; simp at hqd
  have hrlt : r.degree < Dp.degree := degree_modByMonic_lt Pp hDm
  have hlt2 : r.degree < (Dp * q).degree := by
    rw [degree_mul]
    refine lt_of_lt_of_le hrlt ?_
    have : (0 : WithBot ℕ) ≤ q.degree := by
      rw [degree_eq_natDegree hq0]; exact WithBot.coe_le_coe.2 (Nat.zero_le _)
    calc Dp.degree = Dp.degree + 0 := (add_zero _).symm
      _ ≤ Dp.degree + q.degree := add_le_add_right this _
  have hqm : q.leadingCoeff = 1 := by
    have h1 : Pp.leadingCoeff = (r + Dp * q).leadingCoeff := by rw [hdecomp]
    rw [leadingCoeff_add_of_degree_lt hlt2, leadingCoeff_mul, hDm.leadingCoeff, one_mul, hPm.leadingCoeff] at h1
    exact h1.symm
  have hqform : q = X + C (q.coeff 0) := by
    have := eq_X_add_C_of_natDegree_le_one (le_of_eq hqd)
    rw [this]
    have hc1 : q.coeff 1 = 1 := by
      have : q.leadingCoeff = q.coeff 1 := by rw [leadingCoeff, hqd]
      rw [← this, hqm]
    simp [hc1]
  refine ⟨q.coeff 0, fun T hT => ?_⟩
  have hrdeg : r.degree < (t.card : WithBot ℕ) := by
    rw [degree_eq_natDegree hDm.ne_zero, hDd] at hrlt; exact hrlt
  have hinterp := Lagrange.eq_interpolate hinj hrdeg
  have hevalP : ∀ x : ℝ, Pp.eval x = ∏ i ∈ s, (x - a i) := fun x => by rw [hPp, eval_prod]; simp
  have hevalD : ∀ x : ℝ, Dp.eval x = ∏ j ∈ t, (x - b j) := fun x => by rw [hDp, eval_prod]; simp
  have hD0 : ∏ j ∈ t, (T - b j) ≠ 0 := prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 (hT j hj)
  have hrb : ∀ j ∈ t, r.eval (b j) = ∏ i ∈ s, (b j - a i) := fun j hj => by
    have h := congrArg (eval (b j)) hdecomp
    rw [eval_add, eval_mul, hevalD, prod_eq_zero hj (sub_self _), zero_mul, add_zero, hevalP] at h
    exact h
  have hrT : r.eval T = (∏ j ∈ t, (T - b j)) *
      ∑ j ∈ t, (∏ m ∈ t.erase j, (b j - b m))⁻¹ * (T - b j)⁻¹ * ∏ i ∈ s, (b j - a i) := by
    rw [hinterp, Lagrange.eval_interpolate_not_at_node _ hT, Lagrange.eval_nodal]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [Lagrange.nodalWeight, prod_inv_distrib, hrb j hj]
  have hPT : ∏ i ∈ s, (T - a i) = r.eval T + (∏ j ∈ t, (T - b j)) * (T + q.coeff 0) := by
    have h := congrArg (eval T) hdecomp
    rw [eval_add, eval_mul, hevalD, hevalP] at h
    rw [← h, hqform]; simp
  rw [hPT, hrT, add_div, mul_div_cancel_left₀ _ hD0, mul_div_cancel_left₀ _ hD0]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [div_eq_mul_inv, mul_inv]
  ring
end Formalism.FourierDecayAlt.P.MAx3.R
