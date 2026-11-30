-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.gr_ip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:31:16.334293+00:00
-- url     : https://prove2.me/submissions/6622019c-b7a2-4c8c-ad80-c0ca38881dc6

import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b3.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductPullbackIffStatement
import Definitions.hex_0a.hex_2b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GramMatrixTwistedLieModels
import Theorems.hex_6c.hex_59.Thm_GlobalTheory_T_hodge_inner_product_pullback_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.UnitarySelfGeneration
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S S' : Scheme.{0}} {t : SAB H S}
    {t' : SAB H S'} {f : S' ⟶ S} (m : SABMap t' t f) (z' : Sp ℂ ⟶ S') (z : Sp ℂ ⟶ S) (e : z' ≫ f = z)
    (v' w' : epsAt z' ⟶ t'.G) (v w : epsAt z ⟶ t.G) (c : ℂ) (hv : v'.left ≫ m.φ = v.left)
    (hw : w'.left ≫ m.φ = w.left) : HodgeIP t'.G t'.PP.L z' v' w' c ↔ HodgeIP t.G t.PP.L z v w c := by
  subst e
  exact GlobalTheory.T.hodge_inner_product_pullback_iff E H S S' t t' f m z' v' w' v w c hv hw
end PositivityTheory.UnitarySelfGeneration
