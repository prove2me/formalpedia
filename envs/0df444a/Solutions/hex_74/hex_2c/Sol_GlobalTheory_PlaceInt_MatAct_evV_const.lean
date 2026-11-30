-- Prove2me | solution 1 for GlobalTheory.PlaceInt.MatAct.evV_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:52:15.562136+00:00
-- url     : https://prove2.me/submissions/37256cba-4cc7-4243-a4e5-1e44ed4e7ccb

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpecStatement
import Definitions.hex_9c.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MaximalIdealFormalPointsFormModuleStatement
import Definitions.hex_e9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLaws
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
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.MatAct
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable (B : FB V d O) {m : ℕ}
variable {B}
namespace GlobalTheory.PlaceInt.MatAct
theorem _root_.solution {n : ℕ} (x : Fin n → Pt V m d) (hx : ∀ b i, MvPowerSeries.constantCoeff (x b i) = 0) (f : PS V n d)
    (hf : MvPowerSeries.constantCoeff f = 0) : MvPowerSeries.constantCoeff (evV x f) = 0 := by
  have ha : ∀ q : Fin n × Fin d, MvPowerSeries.constantCoeff (x q.1 q.2) = 0 := fun q => hx q.1 q.2
  have hm : ∀ q : Fin n × Fin d, MvPowerSeries.constantCoeff (x q.1 q.2) ∈ maximalIdeal V := fun q => by
    rw [ha q]; exact Ideal.zero_mem _
  have h := (GlobalTheory.T.mvPowerSeriesSubstConstTerms_local_algHom_spec V (Fin n × Fin d) (Fin m × Fin d) (Fin m × Fin d) (fun q => x q.1 q.2) hm).2.2.1 ha f
  show MvPowerSeries.constantCoeff (evC (fun q : Fin n × Fin d => x q.1 q.2) f) = 0
  rw [h]
  exact MvPowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.hasSubst_of_constantCoeff_zero ha) ha hf
end GlobalTheory.PlaceInt.MatAct
