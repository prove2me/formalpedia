-- Prove2me | solution 1 for GlobalTheory.TransUnit.ThetaLaw.quadQ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:22:09.26872+00:00
-- url     : https://prove2.me/submissions/63bc9584-7d40-4b5b-83ea-ff3055690a83

import Mathlib
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
import Definitions.hex_0e.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvalThetaSeriesMulQuadraticPartials
import Theorems.hex_e9.hex_e1.Thm_GlobalTheory_TransUnit_ThetaLaw_canonicalGauge_first_partial_law_eq
import Theorems.hex_7a.hex_5d.Thm_GlobalTheory_TransUnit_ThetaLaw_ph2_eq_subst_exp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_6f.hex_26.Thm_GlobalTheory_TransUnit_evU_val
import Theorems.hex_2c.hex_44.Thm_GlobalTheory_TransUnit_map_lineCoeffCubic
import Theorems.hex_a0.hex_eb.Thm_GlobalTheory_TransUnit_quadQ_map
import Theorems.hex_2e.hex_0d.Thm_GlobalTheory_TransUnit_quadQ_of_diff
import Theorems.hex_8b.hex_ab.Thm_GlobalTheory_TransUnit_quadQ_one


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
open GlobalTheory GlobalTheory.TransUnit GlobalTheory.TransUnit.ThetaLaw
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB V d O) {n : ℕ}
variable (K : Type) [CommRing K] [Algebra ℚ K] [Algebra V K] {h : PS K 2 d}
namespace GlobalTheory.TransUnit.ThetaLaw
theorem _root_.solution (hh : B.IsCanonGauge K h) (w : O) (p₁ p₂ : (PS V 3 d)ˣ) (h₁ : p₁.val = B.ph1) (h₂ : p₂.val = B.ph2)
    (a b c : zeroPts B n) :
    FB.toK K (quadQ (u3 p₁) (u3 p₂) (Sm.act B w) a.1 b.1 c.1).val =
      (expU K n d (c3 (fun x => negH B K hh x (act0 B w x)) a b c)).val := by
  have s1 : quadQ (u3 p₁) (u3 p₂) (Sm.act B w) a.1 b.1 c.1 =
      quadQ (fun x y z : zeroPts B n => u3 p₁ x.1 y.1 z.1) (fun x y z : zeroPts B n => u3 p₂ x.1 y.1 z.1)
        (act0 B w) a b c :=
    quadQ_map (zeroPts B n).subtype (MonoidHom.id _) (p₁ := fun x y z : zeroPts B n => u3 p₁ x.1 y.1 z.1)
      (p₂ := fun x y z : zeroPts B n => u3 p₂ x.1 y.1 z.1) (p₁' := u3 p₁) (p₂' := u3 p₂) (w := act0 B w)
      (w' := Sm.act B w) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) a b c
  let g : (PS V n d)ˣ →* (PS K n d)ˣ := Units.map ((MvPowerSeries.map (algebraMap V K) : PS V n d →+* PS K n d) : PS V n d →* PS K n d)
  have s2 : quadQ (fun x y z : zeroPts B n => g (u3 p₁ x.1 y.1 z.1)) (fun x y z : zeroPts B n => g (u3 p₂ x.1 y.1 z.1))
        (act0 B w) a b c =
      g (quadQ (fun x y z : zeroPts B n => u3 p₁ x.1 y.1 z.1) (fun x y z : zeroPts B n => u3 p₂ x.1 y.1 z.1)
        (act0 B w) a b c) :=
    quadQ_map (MonoidHom.id _) g (p₁ := fun x y z : zeroPts B n => u3 p₁ x.1 y.1 z.1)
      (p₂ := fun x y z : zeroPts B n => u3 p₂ x.1 y.1 z.1)
      (p₁' := fun x y z : zeroPts B n => g (u3 p₁ x.1 y.1 z.1)) (p₂' := fun x y z : zeroPts B n => g (u3 p₂ x.1 y.1 z.1))
      (w := act0 B w) (w' := act0 B w) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) a b c
  have s3 : quadQ (fun x y z : zeroPts B n => g (u3 p₁ x.1 y.1 z.1)) (fun x y z : zeroPts B n => g (u3 p₂ x.1 y.1 z.1))
        (act0 B w) a b c =
      quadQ (fun _ _ _ => (1 : (PS K n d)ˣ)) (fun _ _ _ => 1) (act0 B w) a b c *
        c3 (fun x => expU K n d (negH B K hh x (act0 B w x))) a b c := by
    refine quadQ_of_diff (e := fun x y => expU K n d (negH B K hh x y)) (act0 B w) (fun x y z => ?_) (fun x y z => ?_) a b c
    · show g (u3 p₁ x.1 y.1 z.1) = 1 * (expU K n d (negH B K hh (x * y) z) /
        (expU K n d (negH B K hh x z) * expU K n d (negH B K hh y z)))
      rw [_root_.one_mul, ← map_mul (expU K n d), ← map_div (expU K n d)]
      apply Units.ext
      rw [← canonicalGauge_first_partial_law_eq B K hh x y z]
      show FB.toK K (u3 p₁ x.1 y.1 z.1).val = _
      rw [u3, evU_val, h₁]
    · show g (u3 p₂ x.1 y.1 z.1) = 1 * (expU K n d (negH B K hh x (y * z)) /
        (expU K n d (negH B K hh x y) * expU K n d (negH B K hh x z)))
      rw [_root_.one_mul, ← map_mul (expU K n d), ← map_div (expU K n d)]
      apply Units.ext
      rw [← ph2_eq_subst_exp B K hh x y z]
      show FB.toK K (u3 p₂ x.1 y.1 z.1).val = _
      rw [u3, evU_val, h₂]
  rw [s1]
  show (g (quadQ (fun x y z : zeroPts B n => u3 p₁ x.1 y.1 z.1) (fun x y z : zeroPts B n => u3 p₂ x.1 y.1 z.1)
    (act0 B w) a b c)).val = _
  rw [← s2, s3, quadQ_one, _root_.one_mul]
  exact congrArg Units.val (map_lineCoeffCubic (MonoidHom.id _) (expU K n d) (q := fun x => negH B K hh x (act0 B w x))
    (q' := fun x => expU K n d (negH B K hh x (act0 B w x))) (fun _ => rfl) a b c)
end GlobalTheory.TransUnit.ThetaLaw
