-- Prove2me | solution 1 for GlobalTheory.PlaceInt.MatAct.matV_sm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:12:46.198124+00:00
-- url     : https://prove2.me/submissions/2e26ee1a-18b5-47ea-8118-305c6c38132d

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpecStatement
import Definitions.hex_9c.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MaximalIdealFormalPointsFormModuleStatement
import Definitions.hex_e9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLaws
import Theorems.hex_fd.hex_8c.Thm_GlobalTheory_PlaceInt_MatAct_matV_val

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
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.MatAct
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable (B : FB V d O) {m : ℕ}
variable {B}
namespace GlobalTheory.PlaceInt.MatAct
theorem _root_.solution {n : ℕ} (p : Matrix (Fin n) (Fin n) O) (x : Fin n → Pt V m d) (hx : ∀ b, Sm (x b)) (b : Fin n) :
    Sm (matV B p x b) := by
  have h : matV B p x b = (∑ j, p b j • (⟨x j, hx j⟩ : SP B m)).val :=
    congrFun (matV_val B p fun j => (⟨x j, hx j⟩ : SP B m)) b
  rw [h]
  exact (∑ j, p b j • (⟨x j, hx j⟩ : SP B m)).sm
end GlobalTheory.PlaceInt.MatAct
