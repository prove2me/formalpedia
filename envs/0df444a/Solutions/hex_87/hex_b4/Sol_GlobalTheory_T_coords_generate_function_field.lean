-- Prove2me | solution 1 for GlobalTheory.T.coords_generate_function_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:14:16.283214+00:00
-- url     : https://prove2.me/submissions/5e528475-1fa9-4bb3-8103-2d1a9a018165

import Mathlib
import Definitions.hex_7f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsGenerateFunctionField
import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_0e.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsGenerateFunctionFieldStatement
import Theorems.hex_cd.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_ChartFrac_chartRing_frac


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (o F : Type) [CommRing o] [IsDomain o] [Field F] [Algebra o F] [IsFractionRing o F] (Ω : Type) [Field Ω] [Algebra o Ω] [Algebra F Ω] [IsScalarTower o F Ω] (W : Scheme.{0}) (ξ' : Sp Ω ⟶ W) (κ : Type) (t : κ → Ω), CoordTie F ξ' t → ∃ c₀, t c₀ ≠ 0 ∧ ∀ a : Ω, ∃ g ∈ Algebra.adjoin o (Set.range fun j => t j / t c₀), ∃ h ∈ Algebra.adjoin o (Set.range fun j => t j / t c₀), h ≠ 0 ∧ a = g / h := by
  first | exact @GlobalTheory.CompanionTheory.Ar.SncBase.ChartFrac.chartRing_frac | exact GlobalTheory.CompanionTheory.Ar.SncBase.ChartFrac.chartRing_frac | (intros; apply GlobalTheory.CompanionTheory.Ar.SncBase.ChartFrac.chartRing_frac <;> assumption)
end _root_.GlobalTheory.T
