-- Prove2me | solution 2 for GlobalTheory.ChernPoly.polyIntL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:00:51.733906+00:00
-- url     : https://prove2.me/submissions/eddc9a5e-ff6f-45b4-8fb3-021384d31ca7

import Mathlib
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_51.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyIntEqZeroOfIsHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.ChernPoly
variable {e : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X : Type*} [TopologicalSpace X]
theorem solution (A : FinHolAtlas e X) (P : ι → LocPot X) (g : X → ℝ)
    (F : MvPolynomial ι ℝ) : polyIntL A P g F = polyInt A P F g := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold polyIntL; try unfold polyInt; first | rfl | simp_all | ring | omega | grind | aesop)
