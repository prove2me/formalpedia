-- Prove2me | solution 1 for GlobalTheory.T.exists_chart_generator_pullback_generates_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:45:04.319863+00:00
-- url     : https://prove2.me/submissions/f652b015-93d2-4f66-9753-8568938f70e6

import Mathlib
import Definitions.hex_1d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsChartGeneratorPullbackGeneratesFibre
import Definitions.hex_b6.hex_72.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_MatrixTwoByTwoCongr
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_25.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsChartGeneratorPullbackGeneratesFibreStatement
import Theorems.hex_f0.hex_80.Thm_GlobalTheory_Reg_ChartGenerator_exists_thTie_generator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ReciprocityTheory.ChartRestriction.G.Out.SecTwistSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), ∀ (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (M : MChart Y), ∀ (R : Type) [CommRing R] [Algebra c.F R] (f : Γ(Y.X, M.U) →+* R) (x : Sp R ⟶ Xo.X) (Λ : M.Lift f x), ∃ s : LB.Sec (PPx x), Λ.ThTie s ∧ ∀ s' : LB.Sec (PPx x), ∃! a : R, ∀ i, s'.f i = scal x a i * s.f i := by
  first | exact @GlobalTheory.Reg.ChartGenerator.exists_thTie_generator | exact GlobalTheory.Reg.ChartGenerator.exists_thTie_generator | (intros; apply GlobalTheory.Reg.ChartGenerator.exists_thTie_generator <;> assumption)
end _root_.GlobalTheory.T
