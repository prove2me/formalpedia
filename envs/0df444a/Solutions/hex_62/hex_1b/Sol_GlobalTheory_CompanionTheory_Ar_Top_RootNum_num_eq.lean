-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.RootNum.num_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:44:14.840857+00:00
-- url     : https://prove2.me/submissions/95e97db2-3dda-4cd3-aadd-c60b36d4e128

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2b.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArithmeticIntersectionMultilinearPolarStatement
import Definitions.hex_c3.hex_71.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FunctionalProductLinearFormsStatement
import Definitions.hex_a7.hex_22.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MonomialLinesPermutationStatement
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_48.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PResAboveCover
import Definitions.hex_8c.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerArithAgreement
import Theorems.hex_b1.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_Top_RootNum_arFun_lin
import Theorems.hex_10.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_Top_RootNum_eval_formPoly
import Theorems.hex_21.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_Top_RootNum_polar_swap
import Theorems.hex_1d.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_Top_RootNum_sum_coef_rootC
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_Top_RootNum_word_eq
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.RootNum
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
variable (M : RootModel Ψ N) (II : IntersectionSystem)
variable {M II} {S : PB.AnSys (dimFl Ψ N) (Option (Ψ × Fin N))} {n : ℕ}
theorem solution (hL : ReciprocityTheory.ChartRestriction.G.AI.I2.MetricLocalStatement) (hII : IsFullIntersectionSystem II)
    (R : RealTie M S n) (lam : Wt Ψ N) (s t : ℝ) (ht0 : 0 < t) (ht : t ≤ S.t₀) :
    (n : ℝ) * M.arFun II t (linA lam s ^ (dimFl Ψ N + 1)) =
      eval (PB.gapS (fun x => lam x.1 x.2) (s / M.kA)) (R.Re.FT II t) := by
  have hdeg : (R.Re.deg : ℝ) ≠ 0 := Nat.cast_ne_zero.2 R.Re.deg_pos.ne'
  have hδ : (M.δ : ℝ) = n * R.Re.deg := by exact_mod_cast R.δ_eq
  have hn : (n : ℝ) ≠ 0 := by
    intro h
    have h' : (M.δ : ℝ) = 0 := by rw [hδ, h, zero_mul]
    exact (Nat.cast_ne_zero.2 M.δ_pos.ne') h'
  have e : ∑ w : Fin (dimFl Ψ N + 1) → Option (Ψ × Fin N), (∏ k, M.coef lam s (w k)) *
        II M.K M.ι M.P (dimFl Ψ N + 1) (fun r => M.line t (w r)) =
      ∑ v : Fin (dimFl Ψ N + 1) → Option (Ψ × Fin N),
        (∏ r, PB.gapS (fun x => lam x.1 x.2) (s / M.kA) (v r)) *
          II M.K M.ι M.P (dimFl Ψ N + 1) (fun r => R.Re.line (v r) t) := by
    simp only [word_eq hL II hII R t ht0 ht]
    refine (polar_swap (M.coef lam s) (fun o a => (rootC o a : ℝ)) _).trans ?_
    simp only [sum_coef_rootC]
  rw [arFun_lin M II hII, PB.Realis.FT, eval_formPoly, e, hδ, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [PB.Realis.num]
  field_simp
