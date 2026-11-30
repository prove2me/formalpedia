-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ref.IsPhiAt.nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:56:47.083592+00:00
-- url     : https://prove2.me/submissions/0091b21b-94e4-429b-89ba-40f29695f90e

import Mathlib
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_62.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_WchartLePreimage
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_59.hex_33.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_ValNeBot
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ref
open NumberField IsDedekindDomain IsLocalRing Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
variable [StarRing (𝓞 E)]
omit [StarRing (𝓞 E)]
variable {Xo c}
namespace GlobalTheory.CompanionTheory.Ar.Ref
namespace IsPhiAt
theorem _root_.solution {la : HeightOneSpectrum (𝓞 c.F)} {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io} {t : ℝ}
    (h : IsPhiAt Xo c la T io y t) : 0 ≤ t := by
  obtain ⟨e, ho, I, P, ϖ, Q, β, -, -, -, -, -, hpos, ht⟩ := h
  have he : (0 : ℝ) < e := by exact_mod_cast ho.1
  have := phiC_nonneg _ β hpos
  rw [ht] at this
  exact nonneg_of_mul_nonneg_right this he
end IsPhiAt
end GlobalTheory.CompanionTheory.Ar.Ref
