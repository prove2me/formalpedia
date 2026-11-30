-- Prove2me | solution 1 for GlobalTheory.PlaceInt.ShiftPf.evV_addV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:20:40.000217+00:00
-- url     : https://prove2.me/submissions/88d99d8e-52e8-4eba-a0a9-399afde44cc6

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpecStatement
import Definitions.hex_9c.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MaximalIdealFormalPointsFormModuleStatement
import Definitions.hex_0e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLawsStatement
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupTranslateAutomorphismAndMatrixKernel
import Theorems.hex_55.hex_58.Thm_GlobalTheory_PlaceInt_ShiftPf_evV_comp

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
theorem _root_.solution {m n : ℕ} (F : Fin d → PS V 2 d) {a : Fin m → Pt V n d} (ha : Sm a) {x y : Pt V m d}
    (hx : Sm1 x) (hy : Sm1 y) :
    (fun i => evV a (addV F x y i)) = addV F (fun i => evV a (x i)) (fun i => evV a (y i)) := by
  have hxy : Sm ![x, y] := by
    intro b
    fin_cases b
    · exact hx
    · exact hy
  have e : (fun j i => evV a ((![x, y] : Fin 2 → Pt V m d) j i)) =
      ![fun i => evV a (x i), fun i => evV a (y i)] := by
    funext j l
    fin_cases j <;> rfl
  funext i
  show evV a (evV ![x, y] (F i)) = evV ![fun i => evV a (x i), fun i => evV a (y i)] (F i)
  rw [evV_comp hxy ha, e]
end GlobalTheory.PlaceInt.ShiftPf
