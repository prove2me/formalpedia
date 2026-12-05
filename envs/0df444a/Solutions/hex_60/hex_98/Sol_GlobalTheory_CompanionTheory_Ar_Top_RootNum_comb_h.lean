-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.RootNum.comb_h
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:53:00.10501+00:00
-- url     : https://prove2.me/submissions/7e4f0a14-9a0c-43cd-ac59-3b6064817500

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2b.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArithmeticIntersectionMultilinearPolarStatement
import Definitions.hex_c3.hex_71.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FunctionalProductLinearFormsStatement
import Definitions.hex_a7.hex_22.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MonomialLinesPermutationStatement
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_48.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PResAboveCover
import Definitions.hex_8c.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerArithAgreement
import Theorems.hex_e9.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_combLine_h
import Theorems.hex_c2.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_Top_RootNum_line_none_h
import Theorems.hex_35.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_Top_RootNum_sum_rootC_none
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_Top_RootNum_sum_rootC_some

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
variable {M : RootModel Ψ N} {S : PB.AnSys (dimFl Ψ N) (Option (Ψ × Fin N))} {n : ℕ}
theorem solution (R : RealTie M S n) (t : ℝ) (ht0 : 0 < t) (ht : t ≤ S.t₀) (o : Option (Ψ × Fin N))
    (z : (Σ k, M.ι k) → ℂ) (hz : z ∈ mcPts M.P) :
    (PB.combLine (fun b => R.Re.line b t) (rootC o)).h z = (M.line t o).h z := by
  have hp : ∀ b, 0 < (R.Re.line b t).h z := fun b => (R.Re.line b t).pos z hz.1
  have hlog : Real.log ((PB.combLine (fun b => R.Re.line b t) (rootC o)).h z) =
      ∑ b, rootC o b • Real.log ((R.Re.line b t).h z) := by
    rw [PB.combLine_h, Real.log_prod (fun b _ => (zpow_pos (hp b) _).ne')]
    simp [Real.log_zpow]
  refine Real.log_injOn_pos (Set.mem_Ioi.2 ((PB.combLine (fun b => R.Re.line b t) (rootC o)).pos z hz.1))
    (Set.mem_Ioi.2 ((M.line t o).pos z hz.1)) ?_
  rw [hlog]
  cases o with
  | none =>
    rw [sum_rootC_none (fun b => Real.log ((R.Re.line b t).h z)), line_none_h R t ht0 ht z hz]
    rfl
  | some p =>
    rw [sum_rootC_some (fun b => Real.log ((R.Re.line b t).h z)) (fun q => Real.log ((M.x t q).h z))]
    · rfl
    · intro τ k
      exact R.fund_reg τ k t ht0 ht z hz
