-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.G.LF.InvFun.coeff_lim
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:49:08.590313+00:00
-- url     : https://prove2.me/submissions/45436e71-93bc-42a3-81a3-5cb3d704954a

import Mathlib
import Definitions.hex_6c.hex_6a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_LinearFormDegree_InvFun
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
open MvPowerSeries
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.LF ReciprocityTheory.ChartRestriction.G.LF.InvFun
variable {σ R : Type} [CommRing R]
variable [Fintype σ] [DecidableEq σ] (φ : σ → MvPowerSeries σ R) (L M : Matrix σ σ R)
  (hnl : ∀ i, 2 ≤ (nl φ L i).order)
theorem solution (i : σ) (e : σ →₀ ℕ) : coeff e (lim φ L M i) = coeff e (it φ L M e.degree i) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold coeff; try unfold lim; try unfold e.degree; first | rfl | omega | ring | norm_num | simp_all | grind)
