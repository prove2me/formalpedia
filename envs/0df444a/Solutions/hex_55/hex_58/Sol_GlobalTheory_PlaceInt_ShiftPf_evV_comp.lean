-- Prove2me | solution 1 for GlobalTheory.PlaceInt.ShiftPf.evV_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:09:52.623608+00:00
-- url     : https://prove2.me/submissions/9ea49ad3-b765-4d23-864c-6cbb93fe51c8

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpecStatement
import Definitions.hex_9c.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MaximalIdealFormalPointsFormModuleStatement
import Definitions.hex_0e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLawsStatement
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupTranslateAutomorphismAndMatrixKernel
import Theorems.hex_78.hex_a6.Thm_GlobalTheory_T_mvPowerSeriesSubstConstTerms_local_algHom_spec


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.ShiftPf
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
variable {d : ℕ} {O : Type} [CommRing O] [StarRing O]
namespace GlobalTheory.PlaceInt.ShiftPf
theorem _root_.solution {m n k : ℕ} {a : Fin m → Pt V n d} (ha : Sm a) {b : Fin n → Pt V k d} (hb : Sm b) (f : PS V m d) :
    evV b (evV a f) = evV (fun j i => evV b (a j i)) f := (GlobalTheory.T.mvPowerSeriesSubstConstTerms_local_algHom_spec V (Fin m × Fin d) (Fin n × Fin d) (Fin k × Fin d) (fun p => a p.1 p.2)
    (fun p => ha p.1 p.2)).2.2.2 (fun p => b p.1 p.2) (fun p => hb p.1 p.2) f
end GlobalTheory.PlaceInt.ShiftPf
