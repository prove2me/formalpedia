-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.UH.conjEmb_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:12:12.313383+00:00
-- url     : https://prove2.me/submissions/eb66a709-3367-4cf5-b95f-bd92e0974227

import Definitions.hex_61.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnitHmB
import Definitions.hex_70.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnitHmD
import Theorems.hex_f0.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_UH_conjEmb_eq_conjugate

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.UH
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Complex ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : Data E r) (x : Frame X.Ψ r)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.UH
theorem _root_.solution (τ : X.Ψ) : conjEmb τ.1 ∉ X.Ψ := by
  rw [conjEmb_eq_conjugate]; exact (X.cmType τ.1).1 τ.2
end ReciprocityTheory.ChartRestriction.G.PullbackSections.UH
