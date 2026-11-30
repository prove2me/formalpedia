-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.MajorantOrthogonality.isLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:48:22.37192+00:00
-- url     : https://prove2.me/submissions/21f2b28e-9a2d-494c-bde9-941941fa2005

import Definitions.hex_56.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_NonvanishingNearMaximum
import Definitions.hex_47.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermCOrthonormalCoordinates
import Definitions.hex_92.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PositiveSpanMatrices
import Definitions.hex_5b.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCombinations
import Definitions.hex_87.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianPairingAlgebra
import Definitions.hex_86.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMatMulVec
import Definitions.hex_46.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantOrthogonality

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.MajorantOrthogonality
open NumberField Complex Matrix ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.FD.MajorantOrthogonality
theorem _root_.solution (X : DataX E r) : ReciprocityTheory.MultiplicativeHeights.IsLattice X.L' := by
  refine ⟨X.L'_fg, ?_⟩
  rw [eq_top_iff, ← X.Λ_span, Submodule.span_le]
  intro v hv
  have h := X.NA_sub v hv
  have hNA : (X.NA : E) ≠ 0 := Nat.cast_ne_zero.mpr X.NA_pos.ne'
  have hv' : v = (X.NA : E)⁻¹ • ((X.NA : E) • v) := by
    rw [smul_smul, inv_mul_cancel₀ hNA, one_smul]
  rw [hv']
  exact Submodule.smul_mem _ _ (Submodule.subset_span h)
end ReciprocityTheory.ChartRestriction.G.FD.MajorantOrthogonality
