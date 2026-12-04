-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.TowerOverReals.abs_le_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:22:42.921676+00:00
-- url     : https://prove2.me/submissions/14151182-25e6-4135-b506-a3fd189a637e

import Mathlib
import Definitions.hex_59.hex_f7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_AgreementPos
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_e9.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_KillNoneFormPoly
import Definitions.hex_e3.hex_46.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerArithAgreementStatement
import Definitions.hex_3a.hex_79.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PolarizationPolynomialCoeffBoundStatement
import Definitions.hex_4c.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerI1
import Theorems.hex_1e.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Top_TowerOverReals_linA_eq
import Theorems.hex_6a.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Top_TowerOverReals_coeff_scaleNone
import Theorems.hex_72.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_Top_TowerOverReals_eval_scaleNone
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree
import Theorems.hex_e5.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_PB_eval_toWtS_gapS
import Theorems.hex_14.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_Top_RootNum_linA_eq
import Theorems.hex_23.hex_fb.Thm_GlobalTheory_T_polarization_polynomial_coeff_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.TowerOverReals
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Top.TowerOverReals
theorem _root_.solution (d : ℕ) (Φ : RPA Ψ N →ₗ[ℝ] ℝ) (n k : ℕ) (hn : 0 < n) (hk : 0 < k)
    (Q : MvPolynomial (Option (Ψ × Fin N)) ℝ)
    (h : ∀ (lam : Wt Ψ N) (s : ℝ), (n : ℝ) * Φ (linA lam s ^ d) = eval (PB.gapS (fun x => lam x.1 x.2) (s / k)) Q)
    (m : Option (Ψ × Fin N) →₀ ℕ) (hm : m.degree = d) :
    |Φ (monomial m 1)| ≤ |coeff m (PB.toWtS Q)| := by
  obtain ⟨Pl, -, hev, -, hle⟩ := GlobalTheory.T.polarization_polynomial_coeff_bound (Option (Ψ × Fin N)) d Φ
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set u : ℝ := -(k : ℝ)⁻¹ with hu
  have heq : C (n : ℝ) * Pl = scaleNone u (PB.toWtS Q) := by
    refine MvPolynomial.funext fun c => ?_
    have hs : -c none / (k : ℝ) = u * c none := by rw [hu]; ring
    rw [eval_scaleNone, map_mul, eval_C, hev, ← linA_eq, h, PB.eval_toWtS_gapS, hs]
  have hco := congrArg (coeff m) heq
  rw [coeff_C_mul, coeff_scaleNone] at hco
  have hu1 : |u| ≤ 1 := by
    rw [hu, abs_neg, abs_of_pos (inv_pos.2 (by linarith))]
    exact inv_le_one_of_one_le₀ hkR
  calc |Φ (monomial m 1)| ≤ |coeff m Pl| := hle m hm
    _ ≤ (n : ℝ) * |coeff m Pl| := le_mul_of_one_le_left (abs_nonneg _) hnR
    _ = |(n : ℝ) * coeff m Pl| := by rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ n)]
    _ = |u| ^ m none * |coeff m (PB.toWtS Q)| := by rw [hco, abs_mul, abs_pow]
    _ ≤ |coeff m (PB.toWtS Q)| := mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hu1)
end GlobalTheory.CompanionTheory.Ar.Top.TowerOverReals
