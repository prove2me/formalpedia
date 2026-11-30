-- Prove2me | solution 1 for GlobalTheory.TransUnit.evA_iota_eq_quadN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:36:10.871129+00:00
-- url     : https://prove2.me/submissions/4fce77a8-9498-46f3-a6ef-207c2c4f667b

import Mathlib
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
import Definitions.hex_77.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvalIotaSeriesEqQuadraticInversionPartials
import Theorems.hex_ef.hex_35.Thm_GlobalTheory_TransUnit_IotaLaw_iota_gen
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_7f.hex_36.Thm_GlobalTheory_TransUnit_Sm_sub_act
import Theorems.hex_68.hex_e4.Thm_GlobalTheory_TransUnit_Sm_sub_gen
import Theorems.hex_6f.hex_26.Thm_GlobalTheory_TransUnit_evU_val
import Theorems.hex_1d.hex_fd.Thm_GlobalTheory_TransUnit_quadN_map
import Theorems.hex_75.hex_b5.Thm_GlobalTheory_TransUnit_unitSeriesValueThreePoints_substitution
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory.TransUnit
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing GlobalTheory.PlaceInt.ThetaInt
open GlobalTheory GlobalTheory.TransUnit
namespace GlobalTheory.TransUnit
theorem _root_.solution : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB V d O) (K : Type) [Field K] [Algebra ℚ K] [Algebra V K] [IsFractionRing V K] (h : PS K 2 d) (w0 : O), B.IsCanonGauge K h → ∀ (p₁ p₂ : (PS V 3 d)ˣ), p₁.val = B.ph1 → p₂.val = B.ph2 → ∀ jo : PS V 1 d, IsIota B K h w0 jo → ∀ (n : ℕ) (x : Sm B n), evA ![x] jo = (quadN (u3 p₁) (u3 p₂) (Sm.act B w0) x).val := by
  intro V _ _ _ _ _ d O _ _ B K _ _ _ _ h w0 hh p₁ p₂ e₁ e₂ jo hj n x
  rw [IotaLaw.iota_gen K (IsFractionRing.injective V K) hh w0 p₁ p₂ e₁ e₂ jo hj, ← evU_val,
    ← quadN_map (Sm.sub ![x]) (evU ![x]) (fun y => (Sm.sub_act ![x] w0 y).symm) (fun a b c => unitSeriesValueThreePoints_substitution ![x] p₁ a b c)
      (fun a b c => unitSeriesValueThreePoints_substitution ![x] p₂ a b c) (Sm.gen B 0), Sm.sub_gen]
  rfl
end GlobalTheory.TransUnit
