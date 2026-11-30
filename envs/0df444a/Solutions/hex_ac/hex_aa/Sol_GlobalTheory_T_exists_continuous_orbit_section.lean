-- Prove2me | solution 1 for GlobalTheory.T.exists_continuous_orbit_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:21:27.948107+00:00
-- url     : https://prove2.me/submissions/a5bc079d-e9b6-4e07-a72f-fc68cb626e63

import Mathlib
import Definitions.hex_6f.hex_05.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsContinuousOrbitSection
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_bf.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsContinuousOrbitSectionStatement
import Theorems.hex_80.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_exists_continuousOn_inv_pts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (e : ℕ) (R : AnLogRes P ⊤ e), Nonempty R.X → ∃ r : ((Σ k, ι k) → ℂ) → R.X, (∀ z ∈ mcPts P, SameOrbit (R.lift (r z) (r z)) z) ∧ ContinuousOn r (mcPts P) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.WMan.exists_continuousOn_inv_pts | exact GlobalTheory.CompanionTheory.Ar.PB.WMan.exists_continuousOn_inv_pts | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.WMan.exists_continuousOn_inv_pts <;> assumption)
end _root_.GlobalTheory.T
