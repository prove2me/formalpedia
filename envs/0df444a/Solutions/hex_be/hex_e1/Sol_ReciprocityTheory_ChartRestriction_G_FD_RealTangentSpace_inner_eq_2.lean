-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.FD.RealTangentSpace.inner_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:09.841607+00:00
-- url     : https://prove2.me/submissions/50991e2d-bf04-440e-85e6-296ab327953c

import Definitions.hex_cf.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LatticeSpanMembership
import Definitions.hex_77.hex_87.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_Transference
import Definitions.hex_fd.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_RealTangentSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.FD.RealTangentSpace
open NumberField Complex Module
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable (z : Frame X.Ψ r) (ξ : Fin r → E)
variable [hz : Fact (z ∈ X.dom)]
theorem solution (u v : VT (X := X) z ξ) : inner ℝ u v = MajorantOperators.gI z u.val v.val := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
