-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.RootNum.arith_degrees
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:55:41.675472+00:00
-- url     : https://prove2.me/submissions/5d98752f-3d02-4437-bcf0-9e2cea96dcaf

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2b.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArithmeticIntersectionMultilinearPolarStatement
import Definitions.hex_c3.hex_71.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FunctionalProductLinearFormsStatement
import Definitions.hex_a7.hex_22.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MonomialLinesPermutationStatement
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_48.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PResAboveCover
import Definitions.hex_8c.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerArithAgreement
import Theorems.hex_c8.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_metricLocal
import Theorems.hex_10.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_Top_RootNum_eval_formPoly
import Theorems.hex_16.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_Top_RootNum_exists_lim_arMono
import Theorems.hex_62.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_Top_RootNum_num_eq
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_Top_RootNum_tendsto_arFun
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
theorem solution : PB.Inputs → ∀ II : IntersectionSystem, IsFullIntersectionSystem II → ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (M : RootModel Ψ N) (S : PB.AnSys (dimFl Ψ N) (Option (Ψ × Fin N))) (n : ℕ) (R : RealTie M S n) (lam : Wt Ψ N) (s : ℝ), 0 < n ∧ (∀ t, 0 < t → t ≤ S.t₀ → (n : ℝ) * M.arFun II t (linA lam s ^ (dimFl Ψ N + 1)) = eval (PB.gapS (fun x => lam x.1 x.2) (s / M.kA)) (R.Re.FT II t)) ∧ ((∀ w, Tendsto (fun t => R.Re.num II t w) (𝓝[>] 0) (𝓝 (R.Re.limNum II w))) → 0 < S.t₀ → M.Converges II ∧ (n : ℝ) * M.PP II (linA lam s ^ (dimFl Ψ N + 1)) = eval (PB.gapS (fun x => lam x.1 x.2) (s / M.kA)) (R.Re.PB II)) := by
  intro hI II hII Ψ _ _ N M S n R lam s
  have hL := hI.metricLocal
  refine ⟨Nat.pos_of_ne_zero fun h => M.δ_pos.ne' (R.δ_eq.trans (Nat.mul_eq_zero.2 (Or.inl h))),
    fun t ht0 ht => num_eq hL hII R lam s t ht0 ht, fun hconv h0 => ?_⟩
  have hC : M.Converges II := exists_lim_arMono hL hII R hconv h0
  refine ⟨hC, ?_⟩
  have h1 := (tendsto_arFun hC (linA lam s ^ (dimFl Ψ N + 1))).const_mul (n : ℝ)
  have h2 : Tendsto (fun t => eval (PB.gapS (fun x => lam x.1 x.2) (s / M.kA)) (R.Re.FT II t)) (𝓝[>] 0)
      (𝓝 (eval (PB.gapS (fun x => lam x.1 x.2) (s / M.kA)) (R.Re.PB II))) := by
    simp only [PB.Realis.FT, PB.Realis.PB, eval_formPoly]
    exact tendsto_finset_sum _ fun v _ => (hconv v).mul_const _
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [Ioc_mem_nhdsGT h0] with t ht
  exact num_eq hL hII R lam s t ht.1 ht.2
