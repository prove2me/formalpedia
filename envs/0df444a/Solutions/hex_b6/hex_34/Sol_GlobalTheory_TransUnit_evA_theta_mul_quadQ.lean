-- Prove2me | solution 1 for GlobalTheory.TransUnit.evA_theta_mul_quadQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:59:10.483421+00:00
-- url     : https://prove2.me/submissions/0f7a1b5e-5c89-442e-8cf0-217da3a37fda

import Mathlib
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
import Definitions.hex_0e.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvalThetaSeriesMulQuadraticPartials
import Theorems.hex_e8.hex_1e.Thm_GlobalTheory_TransUnit_ThetaLaw_universal
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_7f.hex_36.Thm_GlobalTheory_TransUnit_Sm_sub_act
import Theorems.hex_68.hex_e4.Thm_GlobalTheory_TransUnit_Sm_sub_gen
import Theorems.hex_6f.hex_26.Thm_GlobalTheory_TransUnit_evU_val
import Theorems.hex_a0.hex_eb.Thm_GlobalTheory_TransUnit_quadQ_map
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
theorem _root_.solution :
    ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB V d O) (K : Type) [Field K] [Algebra ℚ K] [Algebra V K] [IsFractionRing V K] (h : PS K 2 d) (w0 : O), B.IsCanonGauge K h → ∀ (p₁ p₂ : (PS V 3 d)ˣ), p₁.val = B.ph1 → p₂.val = B.ph2 → ∀ Θ : PS V 3 d, IsTheta B K h w0 Θ → ∀ (n : ℕ) (x y z : Sm B n), evA ![x, y, z] Θ * (quadQ (u3 p₁) (u3 p₂) (Sm.act B w0) x y z).val = 1 := by
  intro V _ _ _ _ _ d O _ _ B K _ _ _ _ h w0 hh p₁ p₂ h₁ h₂ Θ hΘ n x y z
  have hu := ThetaLaw.universal B K (IsFractionRing.injective V K) hh w0 p₁ p₂ h₁ h₂ Θ hΘ
  have hm : quadQ (u3 p₁) (u3 p₂) (Sm.act B w0) x y z =
      evU ![x, y, z] (quadQ (u3 p₁) (u3 p₂) (Sm.act B w0) (Sm.gen B 0) (Sm.gen B 1) (Sm.gen B 2)) := by
    have e := quadQ_map (Sm.sub ![x, y, z]) (evU ![x, y, z]) (p₁ := u3 p₁) (p₂ := u3 p₂) (p₁' := u3 p₁)
      (p₂' := u3 p₂) (w := Sm.act B w0) (w' := Sm.act B w0) (fun a => (Sm.sub_act ![x, y, z] w0 a).symm)
      (fun a b c => unitSeriesValueThreePoints_substitution ![x, y, z] p₁ a b c) (fun a b c => unitSeriesValueThreePoints_substitution ![x, y, z] p₂ a b c)
      (Sm.gen B 0) (Sm.gen B 1) (Sm.gen B 2)
    rw [Sm.sub_gen, Sm.sub_gen, Sm.sub_gen] at e
    exact e
  rw [hm, evU_val, ← map_mul (evA ![x, y, z]), hu, map_one]
end GlobalTheory.TransUnit
