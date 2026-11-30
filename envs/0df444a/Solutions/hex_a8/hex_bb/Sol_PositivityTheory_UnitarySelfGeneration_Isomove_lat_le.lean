-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.Isomove.lat_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:59:43.596954+00:00
-- url     : https://prove2.me/submissions/30a21210-694a-4b66-b41e-f59e77f30664

import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_a8.hex_23.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_MvSecValComp
import Definitions.hex_52.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingPullbackIffStatement
import Definitions.hex_b9.hex_83.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LieModelTransportIsomorphism
import Theorems.hex_57.hex_1a.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_extends_pull
import Theorems.hex_fa.hex_f1.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_mv_regAt_le
import Theorems.hex_c5.hex_4e.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_mv_stalk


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
open PositivityTheory.UnitarySelfGeneration.Isomove
open PositivityTheory.UnitarySelfGeneration.Isomove
variable {X X' : Scheme.{0}} {G : Over X} {G' : Over X'} [GrpObj G] [GrpObj G'] {f : X' ⟶ X} {φ : G'.left ⟶ G.left}
  {g : X ⟶ X'} {ψ : G.left ⟶ G'.left} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {ξ' : Sp Ω ⟶ X'}
  {V : Type} [AddCommGroup V] [Module Ω V]
namespace PositivityTheory.UnitarySelfGeneration.Isomove
theorem _root_.solution (hψ : IsGrpPullback G G' g ψ) (fg : f ≫ g = 𝟙 _) (hξ : ξ' ≫ f = ξ)
    {M : LieModel G ξ V} {M' : LieModel G' ξ' V} (hM : ∀ e, (M.pt e).left ≫ ψ = (M'.pt e).left)
    (q' : Cpt ξ') (q : Cpt ξ) (hq : f q'.1 = q.1) (e : V) (he : e ∈ M.lat q) : e ∈ M'.lat q' := by
  obtain ⟨σ, h1, h2, -⟩ := mv_stalk hξ q' q hq
  induction he using Submodule.span_induction with
  | mem e he =>
    obtain ⟨v, hv⟩ := he
    obtain ⟨v', hv', -⟩ := extends_pull hψ fg hξ hM q' q σ h1 h2 e v hv
    exact Submodule.subset_span ⟨v', hv'⟩
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul c a _ ha => exact (M'.lat q').smul_mem ⟨c, mv_regAt_le hξ q' q hq c.2⟩ ha
end PositivityTheory.UnitarySelfGeneration.Isomove
