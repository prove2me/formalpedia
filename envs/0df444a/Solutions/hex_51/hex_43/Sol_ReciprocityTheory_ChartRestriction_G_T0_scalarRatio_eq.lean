-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.T0.scalarRatio_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T13:30:44.221316+00:00
-- url     : https://prove2.me/submissions/a0edc20a-2003-463e-875a-8cb3a38ee32f

import Definitions.hex_93.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_TheoremA
import Definitions.hex_da.hex_96.Def_ReciprocityTheory_SemistableReduction_GaussValExists
import Definitions.hex_e2.hex_50.Def_ReciprocityTheory_SemistableReduction_GaussValLeIffDivMem
import Definitions.hex_19.hex_75.Def_ReciprocityTheory_SemistableReduction_GaussIndepOfLeTrdeg
import Definitions.hex_03.hex_bc.Def_ReciprocityTheory_SemistableReduction_IntegralClosureRankAndResidueTrdegLe
import Definitions.hex_23.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_AlgebraicIndependentResidueOfIsUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open MvPolynomial
namespace ReciprocityTheory.ChartRestriction.G.T0
theorem _root_.solution {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {f g : V} {a : Ω}
    (hg : g ≠ 0) (h : f = a • g) : ratio f g = a := by
  have he : ∃ b : Ω, f = b • g := ⟨a, h⟩
  rw [ratio, dif_pos he]
  exact smul_left_injective Ω hg (he.choose_spec.symm.trans h)
end ReciprocityTheory.ChartRestriction.G.T0
