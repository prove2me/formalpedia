-- Prove2me | solution 1 for Hlawka290.bridge_positive_noncyclic_box_03_bounds_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T03:04:21.347138+00:00
-- url     : https://prove2.me/submissions/402440d2-76d5-4b59-8f06-ab605157ad12

import Definitions.hex_21.hex_c7.Def_Hlawka300BridgePositiveNoncyclicReplayCommon00
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option Elab.async false

section
open HlawkaSchatten.Threshold
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

theorem coordinate_lower_of_gradient_lower {p lower g : ℝ} (hp : 1<p) {v : Fin 3→ℝ}
    (nonzero : v≠0) (j : Fin 3) (gradient : g≤pairMinimumGradient p v j)
    (bound : lower≤signedCoordinatePower (1/(p-1)) g) : lower*lpNorm p v≤v j := by
  have hNorm := lpNorm_pos (zero_lt_one.trans hp) nonzero
  have mono := signedCoordinatePower_monotone
    (show 0≤1/(p-1) from one_div_nonneg.mpr (sub_nonneg.mpr hp.le))
  have ratio := bound.trans (mono gradient)
  rw [signedCoordinatePower_inverts_gradient hp nonzero j] at ratio
  exact (le_div_iff₀ hNorm).mp ratio

end HlawkaSchatten.DiagonalConstruction
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponents310SharedP76D25N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10233732492735, 10233732492738), (10469234390225, 10469234390228), (10706491973108, 10706491973111),
  (10945491832356, 10945491832359), (11186220857770, 11186220857773), (11428666227073, 11428666227076), (11672815395551, 11672815395554),
  (11918656086201, 11918656086204), (12166176280369, 12166176280372), (12415364208838, 12415364208841), (12666208343334, 12666208343337),
  (12918697388440, 12918697388443), (13172820273877, 13172820273880), (13428566147146, 13428566147149), (13685924366490, 13685924366493),
  (13944884494185, 13944884494188), (14205436290115, 14205436290118), (14467569705627, 14467569705630), (14731274877659, 14731274877662),
  (14996542123106, 14996542123109), (15263361933427, 15263361933430), (15531724969479, 15531724969482), (15801622056553, 15801622056556),
  (16073044179621, 16073044179624), (16345982478767, 16345982478770), (16620428244801, 16620428244804), (16896372915043, 16896372915046),
  (17173808069270, 17173808069273), (17452725425824, 17452725425827), (17733116837854, 17733116837857), (18014974289715, 18014974289718),
  (18298289893488, 18298289893491), (18583055885632, 18583055885635), (18869264623759, 18869264623762), (19156908583523, 19156908583526),
  (19445980355619, 19445980355622), (19736472642889, 19736472642892), (20028378257528, 20028378257531), (20321690118386, 20321690118389),
  (20616401248362, 20616401248365), (20912504771892, 20912504771895), (21209993912510, 21209993912513), (21508861990497, 21508861990500),
  (21809102420611, 21809102420614), (22110708709880, 22110708709883), (22413674455477, 22413674455480), (22717993342658, 22717993342661),
  (23023659142762, 23023659142765), (23330665711284, 23330665711287), (23639006985995, 23639006985998), (23948676985131, 23948676985134),
  (24259669805633, 24259669805636), (24571979621438, 24571979621441), (24885600681825, 24885600681828), (25200527309809, 25200527309812),
  (25516753900584, 25516753900587), (25834274920007, 25834274920010), (26153084903132, 26153084903135), (26473178452784, 26473178452787),
  (26794550238169, 26794550238172), (27117194993534, 27117194993537), (27441107516853, 27441107516856), (27766282668557, 27766282668560),
  (28092715370299, 28092715370302)
]

def supportGrid310SharedP76D25N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP76D25N64[i.val]!⟩

theorem supportGridValid310SharedP76D25N64 : supportGrid310SharedP76D25N64.Valid (76/51:ℚ) (76/51:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private theorem pairNormRect0Lower : (10384647748759/10000000000000 : ℝ) ≤ lpNorm (76/25 : ℝ) (![(1 : ℝ),(0 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ) := by
  have h0 : (1 : ℝ) ≤ (1 : ℝ)^(76/25 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (0 : ℝ) ≤ (0 : ℝ)^(76/25 : ℝ) := (by norm_num [Real.zero_rpow])
  have h2 : (243163736853/2000000000000 : ℝ) ≤ (1/2 : ℝ)^(76/25 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1/2:ℚ)) (y:=(243163736853/2000000000000:ℚ)) (p:=(76/25:ℚ)) ⟨1, 1, -1⟩ ⟨243163736853, 125000000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have mass : (2243163736853/2000000000000 : ℝ) ≤ (1 : ℝ)^(76/25 : ℝ) + (0 : ℝ)^(76/25 : ℝ) + (1/2 : ℝ)^(76/25 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (10384647748759/10000000000000 : ℝ) ≤ (2243163736853/2000000000000 : ℝ)^(25/76 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2243163736853/2000000000000:ℚ)) (y:=(10384647748759/10000000000000:ℚ)) (p:=(25/76:ℚ)) ⟨2243163736853, 2000000000000, 0⟩ ⟨10384647748759, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (76/25 : ℝ) (![(1 : ℝ),(0 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(76/25 : ℝ) + (0 : ℝ)^(76/25 : ℝ) + (1/2 : ℝ)^(76/25 : ℝ))^(25/76 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(2243163736853/2000000000000 : ℝ)) mass (by norm_num : 0≤(25/76 : ℝ))
  exact cap.trans hPower
private theorem pairNormRect0Upper : lpNorm (303/100 : ℝ) (![(1 : ℝ),(1 : ℝ),(1 : ℝ)] : Fin 3 → ℝ) ≤ (3592574387057/2500000000000 : ℝ) := by
  have h0 : (1 : ℝ)^(303/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (1 : ℝ)^(303/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h2 : (1 : ℝ)^(303/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have mass : (1 : ℝ)^(303/100 : ℝ) + (1 : ℝ)^(303/100 : ℝ) + (1 : ℝ)^(303/100 : ℝ) ≤ (30000000000003/10000000000000 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (30000000000003/10000000000000 : ℝ)^(100/303 : ℝ) ≤ (3592574387057/2500000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(30000000000003/10000000000000:ℚ)) (y:=(3592574387057/2500000000000:ℚ)) (p:=(100/303:ℚ)) ⟨30000000000003, 20000000000000, 1⟩ ⟨3592574387057, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (303/100 : ℝ) (![(1 : ℝ),(1 : ℝ),(1 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(303/100 : ℝ) + (1 : ℝ)^(303/100 : ℝ) + (1 : ℝ)^(303/100 : ℝ))^(100/303 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1 : ℝ)^(303/100 : ℝ) + (1 : ℝ)^(303/100 : ℝ) + (1 : ℝ)^(303/100 : ℝ)) mass (by norm_num : 0≤(100/303 : ℝ))
  exact hPower.trans cap

private theorem pairNormRect0 {p : ℝ} (ha : (303/100 : ℝ)≤p) (hb : p≤(76/25 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (0 : ℝ)≤|x 1| ∧ |x 1|≤(1 : ℝ))
    (h2 : (1/2 : ℝ)≤|x 2| ∧ |x 2|≤(1 : ℝ)) :
    (10384647748759/10000000000000 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(3592574387057/2500000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(303/100 : ℝ)) (b:=(76/25 : ℝ))
    (x:=x) (lower:=![(1 : ℝ),(0 : ℝ),(1/2 : ℝ)]) (upper:=![(1 : ℝ),(1 : ℝ),(1 : ℝ)])
    (by norm_num) ha hb
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |(0 : ℝ)|≤|x 1|
        rw [abs_of_nonneg (by positivity : 0≤(0 : ℝ))]
        exact h1.1
      · change |(1/2 : ℝ)|≤|x 2|
        rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ))]
        exact h2.1)
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |x 1|≤|(1 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1 : ℝ))]
        exact h1.2
      · change |x 2|≤|(1 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1 : ℝ))]
        exact h2.2)
  exact ⟨pairNormRect0Lower.trans bracket.1,bracket.2.trans pairNormRect0Upper⟩

theorem pairGradient300PositiveNoncyclic303d100To76d25Diag0MinRect0 {p : ℝ} (band : (⟨(303/100:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (0 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(1 : ℝ))
    (h2 : (1/2 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(2386381384979/5000000000000:ℚ), (9262425066547/10000000000000:ℚ)⟩ : RatInterval),(⟨(72535176891/625000000000:ℚ), (9262425066547/10000000000000:ℚ)⟩ : RatInterval),(⟨(72535176891/625000000000:ℚ), (9262425066547/10000000000000:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (303/100 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(76/25 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (1/2 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (0 : ℝ) (1/2 : ℝ)=(1/2 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (1 : ℝ) (1 : ℝ)=(1 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(10384647748759/10000000000000:ℚ), (3592574387057/2500000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect0 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(203/100:ℚ), (51/25:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(203/100:ℚ), (51/25:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(2386381384979/5000000000000:ℚ), (9262425066547/10000000000000:ℚ)⟩ : RatInterval),(⟨(72535176891/625000000000:ℚ), (9262425066547/10000000000000:ℚ)⟩ : RatInterval),(⟨(72535176891/625000000000:ℚ), (9262425066547/10000000000000:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(2386381384979/5000000000000:ℚ), (9262425066547/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(2500000000000/3592574387057:ℚ), (10000000000000/10384647748759:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(2386381384979/5000000000000:ℚ), (9262425066547/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2386381384979/5000000000000 : ℝ)≤(2500000000000/3592574387057 : ℝ)^(51/25 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2500000000000/3592574387057:ℚ)) (y:=(2386381384979/5000000000000:ℚ)) (p:=(51/25:ℚ)) ⟨5000000000000, 3592574387057, -1⟩ ⟨2386381384979, 1250000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (10000000000000/10384647748759 : ℝ)^(203/100 : ℝ)≤(9262425066547/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(10000000000000/10384647748759:ℚ)) (y:=(9262425066547/10000000000000:ℚ)) (p:=(203/100:ℚ)) ⟨20000000000000, 10384647748759, -1⟩ ⟨9262425066547, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(72535176891/625000000000:ℚ), (9262425066547/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(1/2:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1/2 : ℝ)≤x 1 ∧ x 1≤(1 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(1250000000000/3592574387057:ℚ), (10000000000000/10384647748759:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(72535176891/625000000000:ℚ), (9262425066547/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (72535176891/625000000000 : ℝ)≤(1250000000000/3592574387057 : ℝ)^(51/25 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1250000000000/3592574387057:ℚ)) (y:=(72535176891/625000000000:ℚ)) (p:=(51/25:ℚ)) ⟨5000000000000, 3592574387057, -2⟩ ⟨72535176891, 39062500000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (10000000000000/10384647748759 : ℝ)^(203/100 : ℝ)≤(9262425066547/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(10000000000000/10384647748759:ℚ)) (y:=(9262425066547/10000000000000:ℚ)) (p:=(203/100:ℚ)) ⟨20000000000000, 10384647748759, -1⟩ ⟨9262425066547, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(72535176891/625000000000:ℚ), (9262425066547/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(1/2:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1/2 : ℝ)≤x 2 ∧ x 2≤(1 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(1250000000000/3592574387057:ℚ), (10000000000000/10384647748759:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(72535176891/625000000000:ℚ), (9262425066547/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (72535176891/625000000000 : ℝ)≤(1250000000000/3592574387057 : ℝ)^(51/25 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1250000000000/3592574387057:ℚ)) (y:=(72535176891/625000000000:ℚ)) (p:=(51/25:ℚ)) ⟨5000000000000, 3592574387057, -2⟩ ⟨72535176891, 39062500000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (10000000000000/10384647748759 : ℝ)^(203/100 : ℝ)≤(9262425066547/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(10000000000000/10384647748759:ℚ)) (y:=(9262425066547/10000000000000:ℚ)) (p:=(203/100:ℚ)) ⟨20000000000000, 10384647748759, -1⟩ ⟨9262425066547, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2

private theorem pairNormRect1Lower : (1 : ℝ) ≤ lpNorm (76/25 : ℝ) (![(1 : ℝ),(0 : ℝ),(0 : ℝ)] : Fin 3 → ℝ) := by
  have h0 : (1 : ℝ) ≤ (1 : ℝ)^(76/25 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (0 : ℝ) ≤ (0 : ℝ)^(76/25 : ℝ) := (by norm_num [Real.zero_rpow])
  have h2 : (0 : ℝ) ≤ (0 : ℝ)^(76/25 : ℝ) := (by norm_num [Real.zero_rpow])
  have mass : (1 : ℝ) ≤ (1 : ℝ)^(76/25 : ℝ) + (0 : ℝ)^(76/25 : ℝ) + (0 : ℝ)^(76/25 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (1 : ℝ) ≤ (1 : ℝ)^(25/76 : ℝ) := (by norm_num [Real.zero_rpow])
  have value : lpNorm (76/25 : ℝ) (![(1 : ℝ),(0 : ℝ),(0 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(76/25 : ℝ) + (0 : ℝ)^(76/25 : ℝ) + (0 : ℝ)^(76/25 : ℝ))^(25/76 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1 : ℝ)) mass (by norm_num : 0≤(25/76 : ℝ))
  exact cap.trans hPower

private theorem pairNormRect1 {p : ℝ} (ha : (303/100 : ℝ)≤p) (hb : p≤(76/25 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (0 : ℝ)≤|x 1| ∧ |x 1|≤(1 : ℝ))
    (h2 : (0 : ℝ)≤|x 2| ∧ |x 2|≤(1 : ℝ)) :
    (1 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(3592574387057/2500000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(303/100 : ℝ)) (b:=(76/25 : ℝ))
    (x:=x) (lower:=![(1 : ℝ),(0 : ℝ),(0 : ℝ)]) (upper:=![(1 : ℝ),(1 : ℝ),(1 : ℝ)])
    (by norm_num) ha hb
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |(0 : ℝ)|≤|x 1|
        rw [abs_of_nonneg (by positivity : 0≤(0 : ℝ))]
        exact h1.1
      · change |(0 : ℝ)|≤|x 2|
        rw [abs_of_nonneg (by positivity : 0≤(0 : ℝ))]
        exact h2.1)
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |x 1|≤|(1 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1 : ℝ))]
        exact h1.2
      · change |x 2|≤|(1 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1 : ℝ))]
        exact h2.2)
  exact ⟨pairNormRect1Lower.trans bracket.1,bracket.2.trans pairNormRect0Upper⟩

theorem pairGradient300PositiveNoncyclic303d100To76d25Diag0MinRect1 {p : ℝ} (band : (⟨(303/100:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (0 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(1 : ℝ))
    (h2 : (0 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(2386381384979/5000000000000:ℚ), (1:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (303/100 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(76/25 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (0 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (0 : ℝ) (0 : ℝ)=(0 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (1 : ℝ) (1 : ℝ)=(1 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(1:ℚ), (3592574387057/2500000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect1 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(203/100:ℚ), (51/25:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(203/100:ℚ), (51/25:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(2386381384979/5000000000000:ℚ), (1:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(2386381384979/5000000000000:ℚ), (1:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(2500000000000/3592574387057:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(2386381384979/5000000000000:ℚ), (10000000000001/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2386381384979/5000000000000 : ℝ)≤(2500000000000/3592574387057 : ℝ)^(51/25 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2500000000000/3592574387057:ℚ)) (y:=(2386381384979/5000000000000:ℚ)) (p:=(51/25:ℚ)) ⟨5000000000000, 3592574387057, -1⟩ ⟨2386381384979, 1250000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1 : ℝ)^(203/100 : ℝ)≤(10000000000001/10000000000000 : ℝ) from
            (by norm_num [Real.zero_rpow]))
    refine ⟨power.1,?_⟩
    have hUnit := pairMinimumGradient_abs_le_one hp hv (e 0)
    rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e 0] at hUnit
    simpa only [Rat.cast_one] using hUnit
  · change (⟨(0:ℚ), (1:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(0:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (0 : ℝ)≤x 1 ∧ x 1≤(1 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(0:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(0:ℚ), (10000000000001/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (0 : ℝ)≤(0 : ℝ)^(51/25 : ℝ) from
            (by norm_num [Real.zero_rpow]))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1 : ℝ)^(203/100 : ℝ)≤(10000000000001/10000000000000 : ℝ) from
            (by norm_num [Real.zero_rpow]))
    refine ⟨power.1,?_⟩
    have hUnit := pairMinimumGradient_abs_le_one hp hv (e 1)
    rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e 1] at hUnit
    simpa only [Rat.cast_one] using hUnit
  · change (⟨(0:ℚ), (1:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(0:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (0 : ℝ)≤x 2 ∧ x 2≤(1 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(0:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(0:ℚ), (10000000000001/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (0 : ℝ)≤(0 : ℝ)^(51/25 : ℝ) from
            (by norm_num [Real.zero_rpow]))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1 : ℝ)^(203/100 : ℝ)≤(10000000000001/10000000000000 : ℝ) from
            (by norm_num [Real.zero_rpow]))
    refine ⟨power.1,?_⟩
    have hUnit := pairMinimumGradient_abs_le_one hp hv (e 2)
    rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e 2] at hUnit
    simpa only [Rat.cast_one] using hUnit

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p459_supportWords : Array ℕ := #[952673169778009983997166962052183531046502036456770605749289895498360922368280912856025328664131043895800412840478916212670541044770222362149575754220206691643074138045564171811862102896834215428015957980727503385987528970760482928250116021875476437330734800474067406813161221758509985367990306032576450467085838704422159931599806166490401517788887328571856807115324935336502992925612745725811662295552014627447240,
  1035115052714627567215348011373420852379873836684791926752454978035205829642214240071724818213362556419266602363552512103581927873564174869284196921042817250524353178224140292003870736921281172704424994064051927442345866763308709418151763958628223997606912909181209751289274077239090156334075524932165071183409586816974578412807030355827191416912027114056364225671888880416512395021941000256270373035852836300019114,
  115017749587724124884854301366813709798340758562304662407287960794993125232254583858410599898595022287036480322098487968271773051021237133222825874494471540]

private def p459_model : ClippedChartReplay 64 38 12 0 where
  core := ⟨⟨(110347/100000:ℚ),(2488467/1000000:ℚ),(695879/1000000:ℚ),(514084260941/2000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP76D25N64 (by decide) (76/51:ℚ) p459_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(388525225321/5000000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4854958073023/5000000000000:ℚ),(169652269819/1250000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4723156324513/5000000000000:ℚ),(336148879877/2500000000000:ℚ),(78873813641/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2687400229477/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8206629145939/10000000000000:ℚ),(2181896079383/5000000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1782226071897/2500000000000:ℚ),(1629810468867/2500000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8206629145939/10000000000000:ℚ),(2181896079383/5000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20081416443/78125000000:ℚ),(49783550127/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(258717267179/625000000000:ℚ),(-52805488781/200000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20081416443/78125000000:ℚ),(1799876243523/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1782226071897/2500000000000:ℚ),(258717267179/625000000000:ℚ),(193869811611/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(76517210749/625000000000:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(76517210749/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(76517210749/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def p459_tree : ScopedClippedTree 38 12 :=
  .split 0 true
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141988978567356463204782715475202758212532864588438998681892018525973787803357939293031050276090324802269646144742874012441220328584509435526450161309218482391193067144954092404676348383177263960449010683767545752955196345325288840821198925299968 (-904709945574289989/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3113256999267773782623519671489872037934106615295325664337494929121946927405672979542459058540073351670268870510190473169358921857614062631882869764394662910654747769455475634571129611270057307838882939454428819811098604885946303275960342554914944 (-1792873631075286093639/500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3080924448456023717247913900825724557738245171940622210191547735372113679172225196727911524189172048753822870566205364217996456356196813329238171293095444764587901771636060513443512551032595560182734909861742553628943008373617551246394383132733570 (-887126912333656046013/250000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2928675055397440494720197001601347073160690322713547885069042155833775854006347328920069409569714056554850435090271603483769323095718195859046574583526689753544916756038446228603822720484207811165703814428379036151559379523829173126021674714902658 (-168657590088922923/50000000000000000:ℚ) true)))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2975609802456188002766210070661549175987726207740405439220461547245958300991732783508361216305602032061687366289501122861470753952986069242304672888732491891710092642867638816594740098337502460721006845321577768860717444254437327014327957963718784 (-1713604849034233929/500000000000000000:ℚ) true)))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2987404868814668006672819227826087111362839179676909451564316542877595746923941604863845222647123479422818291949758823189968865790544597927866919220265899772974171987731704701967817173060791427477009480308445536024626237401200970610302339731390721 (-172039742670008438583/50000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2975793303087749090984146382446446888048145159349467162183419293687075489679457026840249580137047726900996235479088653695780918986285996362329185562774836138990885198775975293568660468885298820468850665580273718022014401057801853714277883997487232 (-214213818517775319/62500000000000000:ℚ) true)))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3046689013025490467704245632174237115582495879175711686614838042263260912842309634586024710563940261612205988453447698689582505045772537615820039713676005921199949391920826156699202021700467327315070734747606610229005545508937308874706366343852160 (-877269120388658313/250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-9119226435591/10000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2870654525968580297642196180906250887430731400259198399057457376171856285645164304278254592909856205553867496265525443828595417990883975013512448307862976169267977973976882486328837555778955897467901574364416051363000736421168552480488414755328130 (-661265136606972603981/200000000000000000000:ℚ) true))

private theorem p459_cap_checked : ∀ j,ClippedCapPowers.Valid (p459_model.capPower j) (p459_model.caps j) (303/100:ℚ) := by
  decide +kernel

private def p459_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤38) (j : Fin n) :
    Fin 38 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p459_supportThrough32 : ∀ j : Fin 32,((p459_model.core.support (p459_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 32,((p459_model.core.support (p459_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p459_supportThrough38 : ∀ j : Fin 6,((p459_model.core.support (p459_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 6,((p459_model.core.support (p459_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p459_support_checked : ∀ j,((p459_model.core.support j).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p459_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p459_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h38 : j.val<38
  · let offset : Fin 6 := ⟨j.val-32,by omega⟩
    have atIndex : p459_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p459_supportThrough38 offset
    rwa [atIndex] at valid
  omega

private def p459_packedTree0 : ScopedClippedTree 38 12 :=
  .split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141988978567356463204782715475202758212532864588438998681892018525973787803357939293031050276090324802269646144742874012441220328584509435526450161309218482391193067144954092404676348383177263960449010683767545752955196345325288840821198925299968 (-904709945574289989/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3113256999267773782623519671489872037934106615295325664337494929121946927405672979542459058540073351670268870510190473169358921857614062631882869764394662910654747769455475634571129611270057307838882939454428819811098604885946303275960342554914944 (-1792873631075286093639/500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3080924448456023717247913900825724557738245171940622210191547735372113679172225196727911524189172048753822870566205364217996456356196813329238171293095444764587901771636060513443512551032595560182734909861742553628943008373617551246394383132733570 (-887126912333656046013/250000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2928675055397440494720197001601347073160690322713547885069042155833775854006347328920069409569714056554850435090271603483769323095718195859046574583526689753544916756038446228603822720484207811165703814428379036151559379523829173126021674714902658 (-168657590088922923/50000000000000000:ℚ) true))

private theorem p459_packedTree0OK : p459_packedTree0.check p459_model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def p459_packedTree1 : ScopedClippedTree 38 12 :=
  .leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2975609802456188002766210070661549175987726207740405439220461547245958300991732783508361216305602032061687366289501122861470753952986069242304672888732491891710092642867638816594740098337502460721006845321577768860717444254437327014327957963718784 (-1713604849034233929/500000000000000000:ℚ) true)

private theorem p459_packedTree1OK : p459_packedTree1.check p459_model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def p459_packedTree2 : ScopedClippedTree 38 12 :=
  .split 2 false p459_packedTree0 p459_packedTree1

private theorem p459_packedTree2OK : p459_packedTree2.check p459_model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p459_packedTree0OK,p459_packedTree1OK⟩

private def p459_packedTree3 : ScopedClippedTree 38 12 :=
  .leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2987404868814668006672819227826087111362839179676909451564316542877595746923941604863845222647123479422818291949758823189968865790544597927866919220265899772974171987731704701967817173060791427477009480308445536024626237401200970610302339731390721 (-172039742670008438583/50000000000000000000:ℚ) true)

private theorem p459_packedTree3OK : p459_packedTree3.check p459_model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def p459_packedTree4 : ScopedClippedTree 38 12 :=
  .split 1 false p459_packedTree2 p459_packedTree3

private theorem p459_packedTree4OK : p459_packedTree4.check p459_model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p459_packedTree2OK,p459_packedTree3OK⟩

private def p459_packedTree5 : ScopedClippedTree 38 12 :=
  .leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2975793303087749090984146382446446888048145159349467162183419293687075489679457026840249580137047726900996235479088653695780918986285996362329185562774836138990885198775975293568660468885298820468850665580273718022014401057801853714277883997487232 (-214213818517775319/62500000000000000:ℚ) true)

private theorem p459_packedTree5OK : p459_packedTree5.check p459_model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def p459_packedTree6 : ScopedClippedTree 38 12 :=
  .split 2 true p459_packedTree4 p459_packedTree5

private theorem p459_packedTree6OK : p459_packedTree6.check p459_model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p459_packedTree4OK,p459_packedTree5OK⟩

private def p459_packedTree7 : ScopedClippedTree 38 12 :=
  .leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3046689013025490467704245632174237115582495879175711686614838042263260912842309634586024710563940261612205988453447698689582505045772537615820039713676005921199949391920826156699202021700467327315070734747606610229005545508937308874706366343852160 (-877269120388658313/250000000000000000:ℚ) true)

private theorem p459_packedTree7OK : p459_packedTree7.check p459_model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true)=true := by
  decide +kernel

private def p459_packedTree8 : ScopedClippedTree 38 12 :=
  .split 0 false p459_packedTree6 p459_packedTree7

private theorem p459_packedTree8OK : p459_packedTree8.check p459_model ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p459_packedTree6OK,p459_packedTree7OK⟩

private def p459_packedTree9 : ScopedClippedTree 38 12 :=
  .leaf (![asRow (![(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-9119226435591/10000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2870654525968580297642196180906250887430731400259198399057457376171856285645164304278254592909856205553867496265525443828595417990883975013512448307862976169267977973976882486328837555778955897467901574364416051363000736421168552480488414755328130 (-661265136606972603981/200000000000000000000:ℚ) true)

private theorem p459_packedTree9OK : p459_packedTree9.check p459_model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  decide +kernel

private def p459_packedTree10 : ScopedClippedTree 38 12 :=
  .split 0 true p459_packedTree8 p459_packedTree9

private theorem p459_packedTree10OK : p459_packedTree10.check p459_model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p459_packedTree8OK,p459_packedTree9OK⟩

private theorem p459_tree_checked : p459_tree.check p459_model (tailRatioRanges (1:ℚ))=true := by
  rw [show p459_tree=p459_packedTree10 from rfl]
  exact p459_packedTree10OK

private theorem p459_numeric300PositiveNoncyclic303d100To76d25Diag0MinGrouped4Support16 (p : ℝ) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p459_model.core.parameters p X p459_model.core.orders p459_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p459_model.core.signs i (p459_model.core.orders i 0))
    (bank : p459_tree.BanksSound p459_model p X (tailRatioRanges (1:ℚ)))
    (ranges : (tailRatioRanges (1:ℚ)).Contains X p459_model.core.orders p459_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(303/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p459_model.core p (303/100:ℚ) (76/25:ℚ) (76/51:ℚ) supportGrid310SharedP76D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP76D25N64,p459_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p459_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p459_cap_checked,fun j => Fin.elim0 j⟩ ranges p459_tree bank p459_tree_checked

theorem exclude300PositiveNoncyclic303d100To76d25Diag0MinGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (p459_model.core.parameters.k:ℝ) (p459_model.core.parameters.A:ℝ)
      (p459_model.core.parameters.d:ℝ) (pairOrbitRow P) p459_model.core.orders p459_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 0 0+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (tailRatioRanges (1:ℚ)).Contains (pairOrbitRow P) p459_model.core.orders p459_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(303/100:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p459_model.core.parameters.A:ℝ)<3 := by
    change (((2488467/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p459_model.core.parameters.k := by
    change (1:ℝ)<(((110347/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p459_model.core.parameters.d := by
    change (0:ℝ)<(((695879/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p459_model.core.parameters.firstTail:ℝ)=(2514084260941/2000000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)=(2514084260941/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p459_model.core.parameters.firstTail:ℝ)+(p459_model.core.parameters.secondTail:ℝ)=(3592574387057/2500000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)+(((1799876243523/10000000000000:ℚ):ℚ):ℝ)=(3592574387057/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (303/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2514084260941/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(303/100:ℚ)) ⟨2514084260941, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3592574387057/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(303/100:ℚ)) ⟨3592574387057, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (25/51 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/203 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p459_model.core.signs i (p459_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p459_numeric300PositiveNoncyclic303d100To76d25Diag0MinGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · constructor
            · constructor
              · constructor
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 0 0 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 0 0 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 0 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 0 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 0 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 0 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 0 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 0 0 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · intro region
    simp only [RatioRanges.Contains] at region
    have pair0 (r : Fin 3) : (![(⟨(2386381384979/5000000000000:ℚ), (9262425066547/10000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1:ℚ)⟩ : RatInterval)] r).Contains (pairMinimumGradient p (P r) 0) := by
      fin_cases r
      · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
          orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 0
        have ranges := region 0
        rw [show (((tailRatioRanges (1:ℚ)).bisect 0 true true) 0).loM=(0:ℚ) by decide +kernel,
          show (((tailRatioRanges (1:ℚ)).bisect 0 true true) 0).hiM=(1:ℚ) by decide +kernel,
          show (((tailRatioRanges (1:ℚ)).bisect 0 true true) 0).loS=(1/2:ℚ) by decide +kernel,
          show (((tailRatioRanges (1:ℚ)).bisect 0 true true) 0).hiS=(1:ℚ) by decide +kernel] at ranges
        simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
        have m := bracket 1 (0 : ℝ) (1 : ℝ) ranges.1 ranges.2.1
        have t := bracket 2 (1/2 : ℝ) (1 : ℝ) ranges.2.2.1 ranges.2.2.2
        have magnitude := pairGradient300PositiveNoncyclic303d100To76d25Diag0MinRect0 band (P 0) (context.pairNonzero 0) _ pos e head m t ranked 0
        rw [show e 0=0 by rw [he]; rfl] at magnitude
        have orientation : if false then P 0 0≤0 else 0≤P 0 0 := by
          simpa only [show p459_model.core.signs 0 0=true from rfl,if_true,if_false,Bool.false_eq_true] using
            orderedOrbit_pair_orientation ordered 0 0
        exact pairMinimumGradient_contains_from_magnitude hp 0 false orientation magnitude
      · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
          orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 1
        have ranges := region 1
        rw [show (((tailRatioRanges (1:ℚ)).bisect 0 true true) 1).loM=(0:ℚ) by decide +kernel,
          show (((tailRatioRanges (1:ℚ)).bisect 0 true true) 1).hiM=(1:ℚ) by decide +kernel,
          show (((tailRatioRanges (1:ℚ)).bisect 0 true true) 1).loS=(0:ℚ) by decide +kernel,
          show (((tailRatioRanges (1:ℚ)).bisect 0 true true) 1).hiS=(1:ℚ) by decide +kernel] at ranges
        simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
        have m := bracket 1 (0 : ℝ) (1 : ℝ) ranges.1 ranges.2.1
        have t := bracket 2 (0 : ℝ) (1 : ℝ) ranges.2.2.1 ranges.2.2.2
        have magnitude := pairGradient300PositiveNoncyclic303d100To76d25Diag0MinRect1 band (P 1) (context.pairNonzero 1) _ pos e head m t ranked 1
        rw [show e 1=0 by rw [he]; rfl] at magnitude
        have orientation : if false then P 1 0≤0 else 0≤P 1 0 := by
          simpa only [show p459_model.core.signs 1 0=true from rfl,if_true,if_false,Bool.false_eq_true] using
            orderedOrbit_pair_orientation ordered 1 0
        exact pairMinimumGradient_contains_from_magnitude hp 0 false orientation magnitude
      · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
          orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 2
        have ranges := region 2
        rw [show (((tailRatioRanges (1:ℚ)).bisect 0 true true) 2).loM=(0:ℚ) by decide +kernel,
          show (((tailRatioRanges (1:ℚ)).bisect 0 true true) 2).hiM=(1:ℚ) by decide +kernel,
          show (((tailRatioRanges (1:ℚ)).bisect 0 true true) 2).loS=(0:ℚ) by decide +kernel,
          show (((tailRatioRanges (1:ℚ)).bisect 0 true true) 2).hiS=(1:ℚ) by decide +kernel] at ranges
        simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
        have m := bracket 1 (0 : ℝ) (1 : ℝ) ranges.1 ranges.2.1
        have t := bracket 2 (0 : ℝ) (1 : ℝ) ranges.2.2.1 ranges.2.2.2
        have magnitude := pairGradient300PositiveNoncyclic303d100To76d25Diag0MinRect1 band (P 2) (context.pairNonzero 2) _ pos e head m t ranked 1
        rw [show e 1=0 by rw [he]; rfl] at magnitude
        have orientation : if false then P 2 0≤0 else 0≤P 2 0 := by
          simpa only [show p459_model.core.signs 2 0=true from rfl,if_true,if_false,Bool.false_eq_true] using
            orderedOrbit_pair_orientation ordered 2 0
        exact pairMinimumGradient_contains_from_magnitude hp 0 false orientation magnitude
    have refined0 := stationaryRowGradientBounds_of_chart hp context ordered 0 0 hα hβ pair0
    have level0 : (⟨(-4142708005369/5000000000000:ℚ), (1:ℚ)⟩ : RatInterval).Contains (pairMinimumGradient p (pairOrbitRow P 0) 0) :=
      RatInterval.contains_of_endpoints refined0 (by decide +kernel) (by decide +kernel)
    have endpoint0 : (-9119226435591/10000000000000 : ℝ)≤signedCoordinatePower (1/(p-1)) (-4142708005369/5000000000000 : ℝ) := by
      rw [signedCoordinatePower_of_neg (by norm_num : (-4142708005369/5000000000000 : ℝ)<0),
        show -(-4142708005369/5000000000000 : ℝ)=(4142708005369/5000000000000 : ℝ) by norm_num,
        show (-9119226435591/10000000000000 : ℝ)=-(9119226435591/10000000000000 : ℝ) by norm_num]
      exact neg_le_neg ((Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0<(4142708005369/5000000000000 : ℝ)) (by norm_num : (4142708005369/5000000000000 : ℝ)≤1) exponentLo).trans (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(4142708005369/5000000000000:ℚ)) (y:=(9119226435591/10000000000000:ℚ)) (p:=(25/51:ℚ)) ⟨4142708005369, 2500000000000, -1⟩ ⟨9119226435591, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    have bound0 := coordinate_lower_of_gradient_lower hp (context.rowNonzero 0) 0
      (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using level0.1) endpoint0
    intro j
    let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
    change rowOk _
    fin_cases j
    · change rowOk (asRow (![(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-9119226435591/10000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
      have h : (asRow (![(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-9119226435591/10000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow ((fun t => (-9119226435591/10000000000000:ℚ)*rowForm 0 t)-coordForm 0 0) := by
        congr 1
        funext i
        fin_cases i <;> decide +kernel
      rw [h]
      exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_coord,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr bound0)
    · change rowOk (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
      have h : (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 0 0 := by
        congr 1
        funext i
        fin_cases i <;> decide +kernel
      rw [h]
      exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic303d100To76d25Diag0MinCover {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (((110347/100000:ℚ):ℚ):ℝ) (((2488467/1000000:ℚ):ℚ):ℝ)
      (((695879/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 0 0+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (tailRatioRanges (1:ℚ)).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic303d100To76d25Diag0MinGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p461_supportWords : Array ℕ := #[883830289959086451456721339467769066632639827293524414299039381564182801611313605416115478026124940540405353729120981513608047217402516718483710084670401567547821270042178685818661016084764546641954485586549013784841666502344183584329136343126255147186690662509124356770187257395681428895699591153293425658839249912245020492832546121401297393556308656632541370110321741766141065766412756189363947337615577690912869,
  402405807715051812267561782550838660408812113669968205904990825662445281949122055222271541670340421696361838395861798365162004680294742191625067072215026395130462494683265321584823747223758690268417498694859477530753565316726346263679999845248311593194599802677080837677060668585603640781815608027642204655596702435895278268218445659542248941650469992097653005400218370574854801228264512427643517493742669556273068,
  957858958544702058649648222579279877000163672480830947963297506457414987373910029660345260680575363452215139758815230336441625514213439459524387251698471885140167352891730379092532446536627358532609066994315960805702582645036186218548521793102450907998360178047317232212356726554022085563902735445164791727256200998830528547645270381864544228412569807061732456374888087039689095326669771545074585883464414631869605,
  383891412379577262797100036099456403639414137588996506947573242250793684750947736625890920436045193202020142862240654864546861635060944582454976592563001661791134122215884026483568188023217931965763997566277114541751133039231101385511051395525125106281745261509702980812733093740801039198970636584129146355287209273738292444803546511916997424775741450506971123233173158780079180441699240310169528283279624877671368,
  981194527113588113406490534826008194445556040807426991301879635875274140480067504799116016817831366480208569055706281911413438401609849212031278892443472048780672720511668242604858771212704635916942520641048045295086312669983904565374326337642453521513603459228598649731533207851369881401692377475623864500310120177816461832535345825931247068686322220914416909935060990980962357566904659238767807805485383588378978,
  973420454413095189594207828071455429446333218723512521737452956183670907838973901104360222825267943205239369295082815931474972073163671748159399649414573474291228571741670173533751440775419350929258364179397813247739473706143716557050482362094239762340355738760318230965699113611670195004854594528932686176166270649629065975654457437127863484370354942048369953283848639972451440431106627718277022829056525017710901,
  11252490429113922808093549330267803891412699444463981462212257233649143758218581087559825972396000409335565593160337176152399109266538963327477054156993205717609085379977117151717856236104119679766864202931986191403394948750558381780321256633005444590631427255181577179014437656316502387522826906670144287515689]

private def p461_model : ClippedChartReplay 64 108 10 0 where
  core := ⟨⟨(110347/100000:ℚ),(2488467/1000000:ℚ),(695879/1000000:ℚ),(514084260941/2000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP76D25N64 (by decide) (76/51:ℚ) p461_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21557865867/625000000000:ℚ),(-6203669087/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1513101113/312500000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(119848647/25000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4981442061611/5000000000000:ℚ),(43168281231/1250000000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1245373652777/1250000000000:ℚ),(21557865867/625000000000:ℚ),(119848647/25000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9926237989133/10000000000000:ℚ),(21557865867/625000000000:ℚ),(42743665433/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1513101113/312500000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9926237989133/10000000000000:ℚ),(1995360383/31250000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4854958073023/5000000000000:ℚ),(169652269819/1250000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(29977003729/2000000000000:ℚ)⟩]]
  bank := ![]

private def p461_tree : ScopedClippedTree 108 10 :=
  .split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3143413146634335487900558439449839007712131659829247763928589738595045049578979680012083315034074986621546831383660155347530220741179575616718934700962595527937256507300979571519570756249186147152332675143588819601234223100328008228811244282282240 (-1810240023946038927/500000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141659250463037009290021330079328411343297728199185155066887524346170480931356772891588683892480141191852297785412018816118207612947768310261750740823182380617627689257282058899056864998598488730653831840566600879659908581834509051256380767305985 (-72369199235483859/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3143351128890723497782164790215721935196229359147072442699997334078675773140730859500906705199525109032752895597647907810952006810127434367800178788259480208326902196537882232739921308322873243070779792299085821725974022697184684482398173319364865 (-905102175020276719/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141004977593742191934621500221108028675789633857461033412164807521744802574011458064837717194808875752769078472495590153820960062140124779138265978095249912278235338182024060955472041801240965335628946252224429541318546218402041123283550528831748 (-904426609342930399/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141868251040417293179756706983964570937877202721664858585370648997479590015826068961192284701431531448162564080796666679530903358084839878961196685806576075189030570912012078240331255652967852603513476592630143405845723108491274598621837354041604 (-904675209460842051/250000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3142116738765767716702791238308752178757965672701244688929957462841290761490404784854746031696709866413786473993154738869371659798811692942073083805260895537579115501264199263854814294250648554190127212042667265941411129908554068107354830545797250 (-72379738742760699/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3143458442248002515132192380664760657282875369105939218848750791857902199393179728657461656508772545964897688809885027799550622908988888379166672859348992749380630544729311470173396773669269460658278587707397393464034266022132148844265618225741954 (-362053222061762307/100000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3143148587952324622808599188128277666486240936366980441998842717512771699617902126308203840061535367458464489756845093435766932800109164185230331010099258570479980046314594197554464485168949271329015521302973699292316408345530313141894177734684930 (-22626096289989882317/6250000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3140161187251737473615202517549790425942073734505676961755689165435721483209501514286864718293093350713588793276953547024782597714405789235044211091646555023991807259258195196546161564998921637683025396454319714282179731071315331519611491431973125 (-1808367267150716103/500000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3140904931330317298366447479454402891769537258907291717544743693834678880069301530667402895377306059606781075635193489929307909027641955216799192647745475307794405358863912745087369024361088553783713441402442092166351359904058703966873453461471494 (-45219890046627843449/12500000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3140898263315884213956442012113058696030883796186777111731731104151301872223236006529283018224345910299247146904525669260666252467680648157646673223324776873930644581568287107920924849160491630598936876888870525776567808659932958925187189727789319 (-45219793653750405921/12500000000000000000:ℚ) true)))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3142619079884332571298562755745817751645674425088428355434940807613431932040979379633933954042704639052842105545717066033898015396539005503918415826374207626622303671428529049020254290571304470867192258691080028868455541059722865479269252869357832 (-180978275050062509/50000000000000000:ℚ) true))))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3143392361183095655773341115829651278799846215444710960033246602436457979734934838839363392758195942943138337790519765601837631164311289816120145773797667662959514702024632407516056408139300715555895591425876468817256886439827531143355265853653256 (-452557020449538621/125000000000000000:ℚ) true))

private theorem p461_cap_checked : ∀ j,ClippedCapPowers.Valid (p461_model.capPower j) (p461_model.caps j) (303/100:ℚ) := by
  decide +kernel

private def p461_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤108) (j : Fin n) :
    Fin 108 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p461_supportThrough32 : ∀ j : Fin 32,((p461_model.core.support (p461_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 32,((p461_model.core.support (p461_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p461_supportThrough64 : ∀ j : Fin 32,((p461_model.core.support (p461_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 32,((p461_model.core.support (p461_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p461_supportThrough96 : ∀ j : Fin 32,((p461_model.core.support (p461_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 32,((p461_model.core.support (p461_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p461_supportThrough108 : ∀ j : Fin 12,((p461_model.core.support (p461_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 12,((p461_model.core.support (p461_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p461_support_checked : ∀ j,((p461_model.core.support j).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p461_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p461_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : p461_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p461_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : p461_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := p461_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h108 : j.val<108
  · let offset : Fin 12 := ⟨j.val-96,by omega⟩
    have atIndex : p461_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := p461_supportThrough108 offset
    rwa [atIndex] at valid
  omega

private def p461_packedTree0 : ScopedClippedTree 108 10 :=
  .leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3143413146634335487900558439449839007712131659829247763928589738595045049578979680012083315034074986621546831383660155347530220741179575616718934700962595527937256507300979571519570756249186147152332675143588819601234223100328008228811244282282240 (-1810240023946038927/500000000000000000:ℚ) true)

private theorem p461_packedTree0OK : p461_packedTree0.check p461_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def p461_packedTree1 : ScopedClippedTree 108 10 :=
  .split 0 false
  (.split 2 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141659250463037009290021330079328411343297728199185155066887524346170480931356772891588683892480141191852297785412018816118207612947768310261750740823182380617627689257282058899056864998598488730653831840566600879659908581834509051256380767305985 (-72369199235483859/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3143351128890723497782164790215721935196229359147072442699997334078675773140730859500906705199525109032752895597647907810952006810127434367800178788259480208326902196537882232739921308322873243070779792299085821725974022697184684482398173319364865 (-905102175020276719/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141004977593742191934621500221108028675789633857461033412164807521744802574011458064837717194808875752769078472495590153820960062140124779138265978095249912278235338182024060955472041801240965335628946252224429541318546218402041123283550528831748 (-904426609342930399/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141868251040417293179756706983964570937877202721664858585370648997479590015826068961192284701431531448162564080796666679530903358084839878961196685806576075189030570912012078240331255652967852603513476592630143405845723108491274598621837354041604 (-904675209460842051/250000000000000000:ℚ) true)))

private theorem p461_packedTree1OK : p461_packedTree1.check p461_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def p461_packedTree2 : ScopedClippedTree 108 10 :=
  .split 1 false p461_packedTree0 p461_packedTree1

private theorem p461_packedTree2OK : p461_packedTree2.check p461_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p461_packedTree0OK,p461_packedTree1OK⟩

private def p461_packedTree3 : ScopedClippedTree 108 10 :=
  .split 1 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3142116738765767716702791238308752178757965672701244688929957462841290761490404784854746031696709866413786473993154738869371659798811692942073083805260895537579115501264199263854814294250648554190127212042667265941411129908554068107354830545797250 (-72379738742760699/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3143458442248002515132192380664760657282875369105939218848750791857902199393179728657461656508772545964897688809885027799550622908988888379166672859348992749380630544729311470173396773669269460658278587707397393464034266022132148844265618225741954 (-362053222061762307/100000000000000000:ℚ) true))

private theorem p461_packedTree3OK : p461_packedTree3.check p461_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p461_packedTree4 : ScopedClippedTree 108 10 :=
  .split 0 true p461_packedTree2 p461_packedTree3

private theorem p461_packedTree4OK : p461_packedTree4.check p461_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p461_packedTree2OK,p461_packedTree3OK⟩

private def p461_packedTree5 : ScopedClippedTree 108 10 :=
  .split 0 true
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3143148587952324622808599188128277666486240936366980441998842717512771699617902126308203840061535367458464489756845093435766932800109164185230331010099258570479980046314594197554464485168949271329015521302973699292316408345530313141894177734684930 (-22626096289989882317/6250000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3140161187251737473615202517549790425942073734505676961755689165435721483209501514286864718293093350713588793276953547024782597714405789235044211091646555023991807259258195196546161564998921637683025396454319714282179731071315331519611491431973125 (-1808367267150716103/500000000000000000:ℚ) true))

private theorem p461_packedTree5OK : p461_packedTree5.check p461_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p461_packedTree6 : ScopedClippedTree 108 10 :=
  .split 2 true p461_packedTree4 p461_packedTree5

private theorem p461_packedTree6OK : p461_packedTree6.check p461_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p461_packedTree4OK,p461_packedTree5OK⟩

private def p461_packedTree7 : ScopedClippedTree 108 10 :=
  .split 2 true
  (.split 0 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3140904931330317298366447479454402891769537258907291717544743693834678880069301530667402895377306059606781075635193489929307909027641955216799192647745475307794405358863912745087369024361088553783713441402442092166351359904058703966873453461471494 (-45219890046627843449/12500000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3140898263315884213956442012113058696030883796186777111731731104151301872223236006529283018224345910299247146904525669260666252467680648157646673223324776873930644581568287107920924849160491630598936876888870525776567808659932958925187189727789319 (-45219793653750405921/12500000000000000000:ℚ) true)))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3142619079884332571298562755745817751645674425088428355434940807613431932040979379633933954042704639052842105545717066033898015396539005503918415826374207626622303671428529049020254290571304470867192258691080028868455541059722865479269252869357832 (-180978275050062509/50000000000000000:ℚ) true))

private theorem p461_packedTree7OK : p461_packedTree7.check p461_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p461_packedTree8 : ScopedClippedTree 108 10 :=
  .split 1 true p461_packedTree6 p461_packedTree7

private theorem p461_packedTree8OK : p461_packedTree8.check p461_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p461_packedTree6OK,p461_packedTree7OK⟩

private def p461_packedTree9 : ScopedClippedTree 108 10 :=
  .leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3143392361183095655773341115829651278799846215444710960033246602436457979734934838839363392758195942943138337790519765601837631164311289816120145773797667662959514702024632407516056408139300715555895591425876468817256886439827531143355265853653256 (-452557020449538621/125000000000000000:ℚ) true)

private theorem p461_packedTree9OK : p461_packedTree9.check p461_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def p461_packedTree10 : ScopedClippedTree 108 10 :=
  .split 2 false p461_packedTree8 p461_packedTree9

private theorem p461_packedTree10OK : p461_packedTree10.check p461_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p461_packedTree8OK,p461_packedTree9OK⟩

private theorem p461_tree_checked : p461_tree.check p461_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  rw [show p461_tree=p461_packedTree10 from rfl]
  exact p461_packedTree10OK

private theorem p461_numeric300PositiveNoncyclic303d100To76d25Diag0MaxTeicagkgckaeGrouped4Support16 (p : ℝ) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p461_model.core.parameters p X p461_model.core.orders p461_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p461_model.core.signs i (p461_model.core.orders i 0))
    (bank : p461_tree.BanksSound p461_model p X ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false))
    (ranges : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains X p461_model.core.orders p461_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(303/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p461_model.core p (303/100:ℚ) (76/25:ℚ) (76/51:ℚ) supportGrid310SharedP76D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP76D25N64,p461_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p461_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p461_cap_checked,fun j => Fin.elim0 j⟩ ranges p461_tree bank p461_tree_checked

theorem exclude300PositiveNoncyclic303d100To76d25Diag0MaxTeicagkgckaeGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (p461_model.core.parameters.k:ℝ) (p461_model.core.parameters.A:ℝ)
      (p461_model.core.parameters.d:ℝ) (pairOrbitRow P) p461_model.core.orders p461_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 0 0+(-279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) p461_model.core.orders p461_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(303/100:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p461_model.core.parameters.A:ℝ)<3 := by
    change (((2488467/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p461_model.core.parameters.k := by
    change (1:ℝ)<(((110347/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p461_model.core.parameters.d := by
    change (0:ℝ)<(((695879/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p461_model.core.parameters.firstTail:ℝ)=(2514084260941/2000000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)=(2514084260941/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p461_model.core.parameters.firstTail:ℝ)+(p461_model.core.parameters.secondTail:ℝ)=(3592574387057/2500000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)+(((1799876243523/10000000000000:ℚ):ℚ):ℝ)=(3592574387057/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (303/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2514084260941/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(303/100:ℚ)) ⟨2514084260941, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3592574387057/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(303/100:ℚ)) ⟨3592574387057, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (25/51 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/203 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p461_model.core.signs i (p461_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p461_numeric300PositiveNoncyclic303d100To76d25Diag0MaxTeicagkgckaeGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · intro region
    intro j
    let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
    change rowOk _
    fin_cases j
    · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
      have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
        congr 1
        funext i
        fin_cases i <;> decide +kernel
      rw [h]
      exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic303d100To76d25Diag0MaxCoverTeicagkgckae {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (((110347/100000:ℚ):ℚ):ℝ) (((2488467/1000000:ℚ):ℚ):ℝ)
      (((695879/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 0 0+(-279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic303d100To76d25Diag0MaxTeicagkgckaeGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p469_supportWords : Array ℕ := #[1043352482701054756523028830715692510882090502908295258916806920317398465246900257741169434337423053171931661230331076382469865420566394244868554320845043992764521026440863198774578235209491741619191543657467232226903272486991124530559379560846113557556439577229152624710634342867779087526974371425454313284993864247505622838037711002797958958060733506977752263443190718312497811973048797445959724864002399816695329,
  23919365934417780674017324988226879922423482412904203581248084336561579754660194045124134355707558069679887167188554788996418478006919504178821463359105472512235922526144285723192949781398494259570115571892005758944768047762092492345576111109669924442476735751273381150766333863235239967808234689668116474479169]

private def p469_model : ClippedChartReplay 64 28 10 0 where
  core := ⟨⟨(110347/100000:ℚ),(2488467/1000000:ℚ),(695879/1000000:ℚ),(514084260941/2000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP76D25N64 (by decide) (76/51:ℚ) p469_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1513101113/312500000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21557865867/625000000000:ℚ),(-6203669087/250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4981442061611/5000000000000:ℚ),(43168281231/1250000000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9926237989133/10000000000000:ℚ),(21557865867/625000000000:ℚ),(42743665433/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(119848647/25000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1513101113/312500000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9926237989133/10000000000000:ℚ),(1995360383/31250000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4981442061611/5000000000000:ℚ),(43168281231/1250000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4854958073023/5000000000000:ℚ),(169652269819/1250000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(29977003729/2000000000000:ℚ)⟩]]
  bank := ![]

private def p469_tree : ScopedClippedTree 28 10 :=
  .split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3136291811407745039827222254723127551988958907139545754445321171818423635877761981598493537438331440075033728007933394067968166044731192407489717947382946017058749971804624103622736038833316015646494861374377170553210328995380549530689757533728898 (-451534753029052247151/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3132943296050527797698676845904942706166742015109848130298356851199074102976229175939041273604241305879116253480091031106479854343127632673082969129097577884672873172937089721884172821605995641739989382757847342394431580694621753655461481254916224 (-360842128658506221/100000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3136291811407745039827222254723127551988958907139545754445321171818423635877761981598493537438331440075033728007933394067968166548316843961191168803743982943686233708329112281625478056994579838016598486631432919926661894407092345241329461179216002 (-451534755737770495651/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3130847924608857636768715986190087789243375867858149132346782107280988369279653117958394879273453857488337571671335124405182436799070649103237987898617506698987161234212833533881600108539436379712086549116845510171577472158368278528326895718068354 (-360600783266993031/100000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3132943296050527797698676845904942706166742015109848130298356851199074102976229175939041273604241305879116253480091031106479854846713130312701518706951827475262626253844707736963506074358012553976802679470165024180044793715813422147726879954210944 (-1804210660034323787/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3128726037391045073303209389391987502012340829427649433907447143910302154760920414208828997648868291312390452732426773784550685849049995002554511310340787231136515972550502892192976885789455444499522052846991692234896505628147098586562805673103488 (-900890987778794849/250000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3101732013540756433498032378912941400532127298720651664570416179032632128627579547957345667988052766994260877994924160564617297297092761303319831403150666205978308714837809739730911325016003876086380474956265276008877112026633489920931568595374210 (-22327957619012898979/6250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3101732013540756433498032378912941400532127298720651664570416179032632128627579547957345667988052766994260877994924160564617296792793102301395192600371419459257016621253548804499245414940803535053132102830249699945945911053800576185882150257954946 (-44655914560421392733/12500000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3131936425871162761651540410054843239921832395646851411621862497069378555240431571563550372399134014333348532317636665425672255780489983949560827370408078517794589297860374410080556042054662730791290160967073522565531381385405232445803681795367042 (-360726160796312707/100000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3090390346116781239159683766772757800446334470823811458207892304063554476854685761311817664990036830223761816657875458840358710961973915052679123267464287170626710990476236646844060445821687545874051732427634766611376663413828251344078047834849410 (-1779705103395552861/500000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3139780876006680954573557015404533594153527562823851048887099882327313017041101828276897143148947311667149598402749924308800727531951016790046194388323244552056435631118931823078072291449933505120407367310573201961905288434805347659339968570974338 (-1808148284834868999/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3136239196606360499636716003103218294736113698725472883396172563854013704630491266697533403855729550575672219217592183968209691397531909889702450363229780707962287154163502068309515155344556732338755703100943286195863004416024150796150243393699970 (-180610869567743083171/50000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3137108486894185026657997434105887443631489344282246672872233341280681122629248568277128603360204274713095453147306122674726459260250792797760673847408477791957397478462960973705884337681332043129633224212867631940726575734742304904645240929509506 (-1806609274365241337/500000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3118152233504105728029409307325620574425018817053057504766104076903406584092536452078917173941179833719558682959964629991640692864992277885431569571575641574861286823280544526083062973439831862725446541593060657506714637635636206364676903997436034 (-1795692735718924261/500000000000000000:ℚ) true))

private theorem p469_cap_checked : ∀ j,ClippedCapPowers.Valid (p469_model.capPower j) (p469_model.caps j) (303/100:ℚ) := by
  decide +kernel

private theorem p469_support_checked : ∀ j,((p469_model.core.support j).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 28,((p469_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private def p469_packedTree0 : ScopedClippedTree 28 10 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3136291811407745039827222254723127551988958907139545754445321171818423635877761981598493537438331440075033728007933394067968166044731192407489717947382946017058749971804624103622736038833316015646494861374377170553210328995380549530689757533728898 (-451534753029052247151/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3132943296050527797698676845904942706166742015109848130298356851199074102976229175939041273604241305879116253480091031106479854343127632673082969129097577884672873172937089721884172821605995641739989382757847342394431580694621753655461481254916224 (-360842128658506221/100000000000000000:ℚ) true))

private theorem p469_packedTree0OK : p469_packedTree0.check p469_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def p469_packedTree1 : ScopedClippedTree 28 10 :=
  .split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3136291811407745039827222254723127551988958907139545754445321171818423635877761981598493537438331440075033728007933394067968166548316843961191168803743982943686233708329112281625478056994579838016598486631432919926661894407092345241329461179216002 (-451534755737770495651/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3130847924608857636768715986190087789243375867858149132346782107280988369279653117958394879273453857488337571671335124405182436799070649103237987898617506698987161234212833533881600108539436379712086549116845510171577472158368278528326895718068354 (-360600783266993031/100000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3132943296050527797698676845904942706166742015109848130298356851199074102976229175939041273604241305879116253480091031106479854846713130312701518706951827475262626253844707736963506074358012553976802679470165024180044793715813422147726879954210944 (-1804210660034323787/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3128726037391045073303209389391987502012340829427649433907447143910302154760920414208828997648868291312390452732426773784550685849049995002554511310340787231136515972550502892192976885789455444499522052846991692234896505628147098586562805673103488 (-900890987778794849/250000000000000000:ℚ) true)))

private theorem p469_packedTree1OK : p469_packedTree1.check p469_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def p469_packedTree2 : ScopedClippedTree 28 10 :=
  .split 1 false p469_packedTree0 p469_packedTree1

private theorem p469_packedTree2OK : p469_packedTree2.check p469_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p469_packedTree0OK,p469_packedTree1OK⟩

private def p469_packedTree3 : ScopedClippedTree 28 10 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3101732013540756433498032378912941400532127298720651664570416179032632128627579547957345667988052766994260877994924160564617297297092761303319831403150666205978308714837809739730911325016003876086380474956265276008877112026633489920931568595374210 (-22327957619012898979/6250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3101732013540756433498032378912941400532127298720651664570416179032632128627579547957345667988052766994260877994924160564617296792793102301395192600371419459257016621253548804499245414940803535053132102830249699945945911053800576185882150257954946 (-44655914560421392733/12500000000000000000:ℚ) true))

private theorem p469_packedTree3OK : p469_packedTree3.check p469_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p469_packedTree4 : ScopedClippedTree 28 10 :=
  .split 0 true p469_packedTree2 p469_packedTree3

private theorem p469_packedTree4OK : p469_packedTree4.check p469_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p469_packedTree2OK,p469_packedTree3OK⟩

private def p469_packedTree5 : ScopedClippedTree 28 10 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3131936425871162761651540410054843239921832395646851411621862497069378555240431571563550372399134014333348532317636665425672255780489983949560827370408078517794589297860374410080556042054662730791290160967073522565531381385405232445803681795367042 (-360726160796312707/100000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3090390346116781239159683766772757800446334470823811458207892304063554476854685761311817664990036830223761816657875458840358710961973915052679123267464287170626710990476236646844060445821687545874051732427634766611376663413828251344078047834849410 (-1779705103395552861/500000000000000000:ℚ) true))

private theorem p469_packedTree5OK : p469_packedTree5.check p469_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p469_packedTree6 : ScopedClippedTree 28 10 :=
  .split 2 true p469_packedTree4 p469_packedTree5

private theorem p469_packedTree6OK : p469_packedTree6.check p469_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p469_packedTree4OK,p469_packedTree5OK⟩

private def p469_packedTree7 : ScopedClippedTree 28 10 :=
  .split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3139780876006680954573557015404533594153527562823851048887099882327313017041101828276897143148947311667149598402749924308800727531951016790046194388323244552056435631118931823078072291449933505120407367310573201961905288434805347659339968570974338 (-1808148284834868999/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3136239196606360499636716003103218294736113698725472883396172563854013704630491266697533403855729550575672219217592183968209691397531909889702450363229780707962287154163502068309515155344556732338755703100943286195863004416024150796150243393699970 (-180610869567743083171/50000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3137108486894185026657997434105887443631489344282246672872233341280681122629248568277128603360204274713095453147306122674726459260250792797760673847408477791957397478462960973705884337681332043129633224212867631940726575734742304904645240929509506 (-1806609274365241337/500000000000000000:ℚ) true))

private theorem p469_packedTree7OK : p469_packedTree7.check p469_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p469_packedTree8 : ScopedClippedTree 28 10 :=
  .split 1 true p469_packedTree6 p469_packedTree7

private theorem p469_packedTree8OK : p469_packedTree8.check p469_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p469_packedTree6OK,p469_packedTree7OK⟩

private def p469_packedTree9 : ScopedClippedTree 28 10 :=
  .leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3118152233504105728029409307325620574425018817053057504766104076903406584092536452078917173941179833719558682959964629991640692864992277885431569571575641574861286823280544526083062973439831862725446541593060657506714637635636206364676903997436034 (-1795692735718924261/500000000000000000:ℚ) true)

private theorem p469_packedTree9OK : p469_packedTree9.check p469_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def p469_packedTree10 : ScopedClippedTree 28 10 :=
  .split 2 false p469_packedTree8 p469_packedTree9

private theorem p469_packedTree10OK : p469_packedTree10.check p469_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p469_packedTree8OK,p469_packedTree9OK⟩

private theorem p469_tree_checked : p469_tree.check p469_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  rw [show p469_tree=p469_packedTree10 from rfl]
  exact p469_packedTree10OK

private theorem p469_numeric300PositiveNoncyclic303d100To76d25Off02MaxTeicagkgckaeGrouped4Support16 (p : ℝ) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p469_model.core.parameters p X p469_model.core.orders p469_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p469_model.core.signs i (p469_model.core.orders i 0))
    (bank : p469_tree.BanksSound p469_model p X ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false))
    (ranges : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains X p469_model.core.orders p469_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(303/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p469_model.core p (303/100:ℚ) (76/25:ℚ) (76/51:ℚ) supportGrid310SharedP76D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP76D25N64,p469_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p469_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p469_cap_checked,fun j => Fin.elim0 j⟩ ranges p469_tree bank p469_tree_checked

theorem exclude300PositiveNoncyclic303d100To76d25Off02MaxTeicagkgckaeGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (p469_model.core.parameters.k:ℝ) (p469_model.core.parameters.A:ℝ)
      (p469_model.core.parameters.d:ℝ) (pairOrbitRow P) p469_model.core.orders p469_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 0 2+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) p469_model.core.orders p469_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(303/100:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p469_model.core.parameters.A:ℝ)<3 := by
    change (((2488467/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p469_model.core.parameters.k := by
    change (1:ℝ)<(((110347/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p469_model.core.parameters.d := by
    change (0:ℝ)<(((695879/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p469_model.core.parameters.firstTail:ℝ)=(2514084260941/2000000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)=(2514084260941/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p469_model.core.parameters.firstTail:ℝ)+(p469_model.core.parameters.secondTail:ℝ)=(3592574387057/2500000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)+(((1799876243523/10000000000000:ℚ):ℚ):ℝ)=(3592574387057/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (303/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2514084260941/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(303/100:ℚ)) ⟨2514084260941, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3592574387057/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(303/100:ℚ)) ⟨3592574387057, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (25/51 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/203 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p469_model.core.signs i (p469_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p469_numeric300PositiveNoncyclic303d100To76d25Off02MaxTeicagkgckaeGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · intro region
    intro j
    let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
    change rowOk _
    fin_cases j
    · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
      have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
        congr 1
        funext i
        fin_cases i <;> decide +kernel
      rw [h]
      exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic303d100To76d25Off02MaxCoverTeicagkgckae {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (((110347/100000:ℚ):ℚ):ℝ) (((2488467/1000000:ℚ):ℚ):ℝ)
      (((695879/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 0 2+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic303d100To76d25Off02MaxTeicagkgckaeGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p483_supportWords : Array ℕ := #[994725324411044425868323417597334786920241635369654381161202867136015337488620956586925937314579677235608738471128232510192923239848917741491764511521281288298898098619501681015931937707499818664240739556964462200603493253788511902976690321304576838188087797189632895582994123093332939855084962583523158734229308528842620793182783768513555682338092940842972895610451925486939954613565009087101794987542451050776983,
  922620385422348794490569142156608791510197153976412082334358017433357226188497663201985228703576318351070990182265900243893732504534062758519481674630622065113240190945056313304624737918824012094773336367159558058259948212373216983481471478192335348891738547346111460599634385670589818266333854535155042772161444079633549819720971728608049301943683855705399833831048824683650688249246157236972726759388703548058108,
  1467845222684958662150035607334636498265651272838349509175752991751823327754658188806138710082373583292340474753728186281215154844]

private def p483_model : ClippedChartReplay 64 37 10 0 where
  core := ⟨⟨(110347/100000:ℚ),(2488467/1000000:ℚ),(695879/1000000:ℚ),(514084260941/2000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP76D25N64 (by decide) (76/51:ℚ) p483_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1513101113/312500000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(119848647/25000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4981442061611/5000000000000:ℚ),(43168281231/1250000000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1245373652777/1250000000000:ℚ),(21557865867/625000000000:ℚ),(119848647/25000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9926237989133/10000000000000:ℚ),(21557865867/625000000000:ℚ),(42743665433/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21557865867/625000000000:ℚ),(-6203669087/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1513101113/312500000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9926237989133/10000000000000:ℚ),(1995360383/31250000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4854958073023/5000000000000:ℚ),(169652269819/1250000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(29977003729/2000000000000:ℚ)⟩]]
  bank := ![]

private def p483_tree : ScopedClippedTree 37 10 :=
  .split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3140849321131824761047180571368495529428082002616647369851539617290872045233199861401271742356302880140894922604686091850547929592310171361943968074981955973166459347294053901498892006786893995445084601771211328116998752224405707733345277043507456 (-1808763601462577515929/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3139540072126087525405283489990693383263982515995649969648563790919379220045308894821433502474975022093740131297414314675217209942753865386554118689299027285642451367749976277525655333670341753544325181382231669388965279628202689248205485211160704 (-1808009618161781251/500000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3094292358765790741312186954859829679103331917905446538788676254674722265700648905016132376630335162680635813834874497356617667264728283431319386158889565274380886411124405119897180932801607399144909380212874251172564709575505796718257255670395011 (-1781952195326840477/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3121022787670529089592790209908308770249079327312340788373218492270784701402268257813180438385488949337744327642775783604247794941973218003841277213849347120789322530969559739414185660847268915004379624588513763494978040524812073187046554809049219 (-22466822823929489/6250000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3094292358765790741312186954859829679103331917905446538788676254674722265700648905016132376630335162680635813834874497356617684062197416917343707486113410201013019429188535443050596554961052609718839785000412800430245104469570556453239779784970368 (-445488044931037147/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3121022787670529089592790209908308770249079327312340788373218492270784701402268257813180438385488949337744327642775783604247794941973218003844852059720782650557536487685891205868929120112848524561765102334831130786374707459361278403096432166580352 (-449336459051505913/125000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3139687940555522876098045083609477591189605300817001802947026136295998064482317980877716355578411036647211313247358823669017306506973954575175252200216942449300503513452509263836446402549958059741145695001931818618032341901976633892009916060631300 (-361618951472770901/100000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3122486442885477428748897519902123768512323111575484727404653736556830813783196288190586070690334881821864015644741822046113236524077550652274241701552954646950056986756503967120380046250288269075446242673867478639275962409689795652523272130494724 (-449547191187175167/125000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3137027793500774629028591237637676138578267464013629553536385100101410670387535778985414475848793002206196841004032666067102967483801909041098956241199918536057407446764784362298827112024175611651282331505870785668728749435402289090908925772099714 (-3613125691848675387/1000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3135741856498621165066859744707912516362679734190299798060253499464285347065929838668763111270795584873753491225851902162874488708658542768753416788625622545639562292722974875017020370879548112156388203679675861605685750086414063065600376959893764 (-1805822292119875241/500000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3119431476444894478760872748021299871850901564606710120601391053004733498040226367899450602763663957626136738351742141133879922565844106783176509775391118503147851468415226306219092110136182430153117701145421684796214470300292277885814804424130822 (-1796429386523046481/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3119568118646905869381669456389354058365676289691188156307132530571109393953057787298969775352097600561685547338104550143013014281947945737509289675555833256376969640291749056146005713756222851487199826034811139378229390717297415345855544280711431 (-1796508109716186589/500000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3124480231294770975547776979404392895619873296093928180908685584280275665253347236865323583622919717031432178497716723029231717668925536302827542454334694105688661973112482605683810571573058393967798914545644769249842356573807219296049156919886088 (-899668440642823759/250000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3142661171725439928515110117277161415330779175702180240942196639532221104025820839639879715644407945955691212673496058821484360930980313167356077993215717922010236854988960852411685672672170684410060011580442056873022347833114775216565211131511048 (-1809807014826759971/500000000000000000:ℚ) true))

private theorem p483_cap_checked : ∀ j,ClippedCapPowers.Valid (p483_model.capPower j) (p483_model.caps j) (303/100:ℚ) := by
  decide +kernel

private def p483_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤37) (j : Fin n) :
    Fin 37 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p483_supportThrough32 : ∀ j : Fin 32,((p483_model.core.support (p483_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 32,((p483_model.core.support (p483_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p483_supportThrough37 : ∀ j : Fin 5,((p483_model.core.support (p483_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 5,((p483_model.core.support (p483_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p483_support_checked : ∀ j,((p483_model.core.support j).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p483_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p483_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h37 : j.val<37
  · let offset : Fin 5 := ⟨j.val-32,by omega⟩
    have atIndex : p483_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p483_supportThrough37 offset
    rwa [atIndex] at valid
  omega

private def p483_packedTree0 : ScopedClippedTree 37 10 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3140849321131824761047180571368495529428082002616647369851539617290872045233199861401271742356302880140894922604686091850547929592310171361943968074981955973166459347294053901498892006786893995445084601771211328116998752224405707733345277043507456 (-1808763601462577515929/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3139540072126087525405283489990693383263982515995649969648563790919379220045308894821433502474975022093740131297414314675217209942753865386554118689299027285642451367749976277525655333670341753544325181382231669388965279628202689248205485211160704 (-1808009618161781251/500000000000000000:ℚ) true))

private theorem p483_packedTree0OK : p483_packedTree0.check p483_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def p483_packedTree1 : ScopedClippedTree 37 10 :=
  .split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3094292358765790741312186954859829679103331917905446538788676254674722265700648905016132376630335162680635813834874497356617667264728283431319386158889565274380886411124405119897180932801607399144909380212874251172564709575505796718257255670395011 (-1781952195326840477/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3121022787670529089592790209908308770249079327312340788373218492270784701402268257813180438385488949337744327642775783604247794941973218003841277213849347120789322530969559739414185660847268915004379624588513763494978040524812073187046554809049219 (-22466822823929489/6250000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3094292358765790741312186954859829679103331917905446538788676254674722265700648905016132376630335162680635813834874497356617684062197416917343707486113410201013019429188535443050596554961052609718839785000412800430245104469570556453239779784970368 (-445488044931037147/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3121022787670529089592790209908308770249079327312340788373218492270784701402268257813180438385488949337744327642775783604247794941973218003844852059720782650557536487685891205868929120112848524561765102334831130786374707459361278403096432166580352 (-449336459051505913/125000000000000000:ℚ) true)))

private theorem p483_packedTree1OK : p483_packedTree1.check p483_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def p483_packedTree2 : ScopedClippedTree 37 10 :=
  .split 1 false p483_packedTree0 p483_packedTree1

private theorem p483_packedTree2OK : p483_packedTree2.check p483_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p483_packedTree0OK,p483_packedTree1OK⟩

private def p483_packedTree3 : ScopedClippedTree 37 10 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3139687940555522876098045083609477591189605300817001802947026136295998064482317980877716355578411036647211313247358823669017306506973954575175252200216942449300503513452509263836446402549958059741145695001931818618032341901976633892009916060631300 (-361618951472770901/100000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3122486442885477428748897519902123768512323111575484727404653736556830813783196288190586070690334881821864015644741822046113236524077550652274241701552954646950056986756503967120380046250288269075446242673867478639275962409689795652523272130494724 (-449547191187175167/125000000000000000:ℚ) true))

private theorem p483_packedTree3OK : p483_packedTree3.check p483_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p483_packedTree4 : ScopedClippedTree 37 10 :=
  .split 0 true p483_packedTree2 p483_packedTree3

private theorem p483_packedTree4OK : p483_packedTree4.check p483_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p483_packedTree2OK,p483_packedTree3OK⟩

private def p483_packedTree5 : ScopedClippedTree 37 10 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3137027793500774629028591237637676138578267464013629553536385100101410670387535778985414475848793002206196841004032666067102967483801909041098956241199918536057407446764784362298827112024175611651282331505870785668728749435402289090908925772099714 (-3613125691848675387/1000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3135741856498621165066859744707912516362679734190299798060253499464285347065929838668763111270795584873753491225851902162874488708658542768753416788625622545639562292722974875017020370879548112156388203679675861605685750086414063065600376959893764 (-1805822292119875241/500000000000000000:ℚ) true))

private theorem p483_packedTree5OK : p483_packedTree5.check p483_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p483_packedTree6 : ScopedClippedTree 37 10 :=
  .split 2 true p483_packedTree4 p483_packedTree5

private theorem p483_packedTree6OK : p483_packedTree6.check p483_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p483_packedTree4OK,p483_packedTree5OK⟩

private def p483_packedTree7 : ScopedClippedTree 37 10 :=
  .split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3119431476444894478760872748021299871850901564606710120601391053004733498040226367899450602763663957626136738351742141133879922565844106783176509775391118503147851468415226306219092110136182430153117701145421684796214470300292277885814804424130822 (-1796429386523046481/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3119568118646905869381669456389354058365676289691188156307132530571109393953057787298969775352097600561685547338104550143013014281947945737509289675555833256376969640291749056146005713756222851487199826034811139378229390717297415345855544280711431 (-1796508109716186589/500000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3124480231294770975547776979404392895619873296093928180908685584280275665253347236865323583622919717031432178497716723029231717668925536302827542454334694105688661973112482605683810571573058393967798914545644769249842356573807219296049156919886088 (-899668440642823759/250000000000000000:ℚ) true))

private theorem p483_packedTree7OK : p483_packedTree7.check p483_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p483_packedTree8 : ScopedClippedTree 37 10 :=
  .split 1 true p483_packedTree6 p483_packedTree7

private theorem p483_packedTree8OK : p483_packedTree8.check p483_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p483_packedTree6OK,p483_packedTree7OK⟩

private def p483_packedTree9 : ScopedClippedTree 37 10 :=
  .leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3142661171725439928515110117277161415330779175702180240942196639532221104025820839639879715644407945955691212673496058821484360930980313167356077993215717922010236854988960852411685672672170684410060011580442056873022347833114775216565211131511048 (-1809807014826759971/500000000000000000:ℚ) true)

private theorem p483_packedTree9OK : p483_packedTree9.check p483_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def p483_packedTree10 : ScopedClippedTree 37 10 :=
  .split 2 false p483_packedTree8 p483_packedTree9

private theorem p483_packedTree10OK : p483_packedTree10.check p483_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p483_packedTree8OK,p483_packedTree9OK⟩

private theorem p483_tree_checked : p483_tree.check p483_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  rw [show p483_tree=p483_packedTree10 from rfl]
  exact p483_packedTree10OK

private theorem p483_numeric300PositiveNoncyclic303d100To76d25Off20MinTeicagkgckaeGrouped4Support16 (p : ℝ) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p483_model.core.parameters p X p483_model.core.orders p483_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p483_model.core.signs i (p483_model.core.orders i 0))
    (bank : p483_tree.BanksSound p483_model p X ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false))
    (ranges : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains X p483_model.core.orders p483_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(303/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p483_model.core p (303/100:ℚ) (76/25:ℚ) (76/51:ℚ) supportGrid310SharedP76D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP76D25N64,p483_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p483_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p483_cap_checked,fun j => Fin.elim0 j⟩ ranges p483_tree bank p483_tree_checked

theorem exclude300PositiveNoncyclic303d100To76d25Off20MinTeicagkgckaeGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (p483_model.core.parameters.k:ℝ) (p483_model.core.parameters.A:ℝ)
      (p483_model.core.parameters.d:ℝ) (pairOrbitRow P) p483_model.core.orders p483_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 2 0+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) p483_model.core.orders p483_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(303/100:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p483_model.core.parameters.A:ℝ)<3 := by
    change (((2488467/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p483_model.core.parameters.k := by
    change (1:ℝ)<(((110347/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p483_model.core.parameters.d := by
    change (0:ℝ)<(((695879/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p483_model.core.parameters.firstTail:ℝ)=(2514084260941/2000000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)=(2514084260941/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p483_model.core.parameters.firstTail:ℝ)+(p483_model.core.parameters.secondTail:ℝ)=(3592574387057/2500000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)+(((1799876243523/10000000000000:ℚ):ℚ):ℝ)=(3592574387057/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (303/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2514084260941/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(303/100:ℚ)) ⟨2514084260941, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3592574387057/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(303/100:ℚ)) ⟨3592574387057, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (25/51 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/203 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p483_model.core.signs i (p483_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p483_numeric300PositiveNoncyclic303d100To76d25Off20MinTeicagkgckaeGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · intro region
    intro j
    let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
    change rowOk _
    fin_cases j
    · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
      have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
        congr 1
        funext i
        fin_cases i <;> decide +kernel
      rw [h]
      exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic303d100To76d25Off20MinCoverTeicagkgckae {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (((110347/100000:ℚ):ℚ):ℝ) (((2488467/1000000:ℚ):ℚ):ℝ)
      (((695879/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 2 0+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic303d100To76d25Off20MinTeicagkgckaeGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p489_supportWords : Array ℕ := #[408067177069404635885689683060437550726619318989596840161230799416913119527964004378296427175982113501008543856771660633360447177747006076819660082886583583342085332247662047930570166385438848635077235108774951764432307339536861713144877673183714763588333941134521935567704964704294925756886071376425625733675881995144907347914928209361505607414944106466744767259315065446815872405752554243085462752211653700927009,
  870349611601564619836760834829154252926664259601178335691183395614534815064066904839540056353410069150817146999800359716927924982156777885513260626781815960605299429704741163416926694819621272169284453271735196675741712796784696714019608815341492775989211146857988057879605907054171457915402091598301552777060771790060008757458631072689633970017984802530169954461925430284668483236859926739129001273414379745685868,
  977726670040891385274012207659682235823138338678955126595278673367722279851495481284761940052275650885008976979318658949054621199946016326470229914936697500617201838576314053015798134072448790995391471252026063164453036089200206313787051906155785430567409077513111394347895504714145709757085690070703607924006182765804140026876011430158976216956822492791733861420284057277374133355433262901803360476936411916905168,
  24182790242278691843661027332545321660701007548668046987657411481992340197047311595009049344830254504607697337340807780438711158097421264789240806825303092371825863807406674127409592523480459145382217381153941696150148441093633713316603625665644491819614086814493859922234272039336459116193012796001691947011446]

private def p489_model : ClippedChartReplay 64 60 10 0 where
  core := ⟨⟨(110347/100000:ℚ),(2488467/1000000:ℚ),(695879/1000000:ℚ),(514084260941/2000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP76D25N64 (by decide) (76/51:ℚ) p489_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1513101113/312500000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(119848647/25000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4981442061611/5000000000000:ℚ),(43168281231/1250000000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1245373652777/1250000000000:ℚ),(21557865867/625000000000:ℚ),(119848647/25000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9926237989133/10000000000000:ℚ),(21557865867/625000000000:ℚ),(42743665433/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21557865867/625000000000:ℚ),(-6203669087/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1513101113/312500000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4981442061611/5000000000000:ℚ),(43168281231/1250000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4854958073023/5000000000000:ℚ),(169652269819/1250000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(29977003729/2000000000000:ℚ)⟩]]
  bank := ![]

private def p489_tree : ScopedClippedTree 60 10 :=
  .split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3142188992953411545263470753154737309167181125704912017001389589757253580360797729474002732241926009828112167395176790938537954270977938156789193903792526867413945281165944085877273797015523868404184726679356163258830623272802127905218638066450561 (-1809535114278883971/500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3142796563674744825928762900696804473631122490277445710638145525449698117714528564397628076870518065290693546055117339020821585823945014511320606951150865381478143631908796906629834220690787865388473305978915854542982921237090436562344284324331778 (-1809884966634610353/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3140735079290798269406414060885945677128060835924185275791626393841853083926664721905990252947385171978868415248459424483862958575388663425271090084418686914180217990783701764325901541978919391575523053908405724966291341110562176946194096294166786 (-180869776461112071/50000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141045272196584605335864121606143734529043277875787071755845553170818389672977638409646931818426189436064528713633912224863522056491497909340460364860917152383210796899131385838634382025730588253406059892537605782890973062160750652798450196140161 (-904438227774994791/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3136984269078440880667749513836979190214827508343366348790053142045632019066272119411166001403007243001832455632447050687751981508659130733781783690446039539009936671951220402186347475404158048996038174034823554162158323278856055144838557617033345 (-225817217650993129/62500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3143319820479206517881652910550821098586236918718319105765871498437776935906380303788124371667285352995890258579671567166870400216736848811495537821861923046930466852332315831650820312022268388436063158391137650756153016951060386674221555892846850 (-1810186312466227513/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141702826979233110025262450279661426558182014611887285410684396884874152539673691619299941753872321187716785349011062343054124146538387407217920514205576163611047342504019484427753537123466985239651094368990825030604827129173324537951900885025027 (-904627534677807353/250000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3142836102916577416569002833358203549069365225121489667182969200031781877482948648820648698606461833722822478880662282511692489431464255970079492838253496894443397281020645232986915576483385103672724008361440493130603239525622737951858422316576898 (-180990775943325861/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3143403379035068243832189614254229013630615269260078202181142629365818539702475744049528860259818091564290000305457544031577365686872834417619701466916603808850810746099867459423539412662077192398945754364047083670201173899641743975693116509175938 (-905117212193220099/250000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3130318260259276926682317025280586681019136929289426819405648930864215640870587050952147634451469564214195568089553202728413698618149241151148508712995797173820126996036171372428977961225190180512418121674836939055016298082217041565560658243584257 (-45067472896564216203/12500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3127581509179345059770088712533091237609059230336993834864555428139215770048754121762156398729474370921374689179335949932816995261736871144533545197096203816127466818948009623822825185291527517609218232509666348631705738750108140662460172707410050 (-1801122887782734189/500000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3136337966570147428007865664498613360477276380113465247287717316465389853415630767212645706082924867008671126360183560637910472928612451385887217456692095779546761924249989468383650174221957117102048144569076749292820817788843934746584446499045505 (-1806165562298206809/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3140880551402547224870401538892516150495076438383785427520266893013625194898372506289385483814805979541721009025414119017134049404850966909231773137068779806558935054195233958164127491651759008177242961093853684964512867687618329140775399619264775 (-1808781541160707007/500000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3127715911345257794332800634545845711337571662776871253043818920220723264601902671965256689146096808840353580313757034136019728134746985242898633934905433131014147850630180749996328254906032934629216927832609900175609839127912455245643929254592776 (-900600131661866499/250000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3135654963935542511809730195948128645677274064764720797554538468822673634047525268833087350466831979108965842189132447927057881903490818271871858605535846579679685964802756352477333169454569158194275986245534826745534209093959937298883768470176008 (-902886157313242683/250000000000000000:ℚ) true))

private theorem p489_cap_checked : ∀ j,ClippedCapPowers.Valid (p489_model.capPower j) (p489_model.caps j) (303/100:ℚ) := by
  decide +kernel

private def p489_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤60) (j : Fin n) :
    Fin 60 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p489_supportThrough32 : ∀ j : Fin 32,((p489_model.core.support (p489_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 32,((p489_model.core.support (p489_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p489_supportThrough60 : ∀ j : Fin 28,((p489_model.core.support (p489_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 28,((p489_model.core.support (p489_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p489_support_checked : ∀ j,((p489_model.core.support j).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p489_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p489_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h60 : j.val<60
  · let offset : Fin 28 := ⟨j.val-32,by omega⟩
    have atIndex : p489_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p489_supportThrough60 offset
    rwa [atIndex] at valid
  omega

private def p489_packedTree0 : ScopedClippedTree 60 10 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3142188992953411545263470753154737309167181125704912017001389589757253580360797729474002732241926009828112167395176790938537954270977938156789193903792526867413945281165944085877273797015523868404184726679356163258830623272802127905218638066450561 (-1809535114278883971/500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3142796563674744825928762900696804473631122490277445710638145525449698117714528564397628076870518065290693546055117339020821585823945014511320606951150865381478143631908796906629834220690787865388473305978915854542982921237090436562344284324331778 (-1809884966634610353/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3140735079290798269406414060885945677128060835924185275791626393841853083926664721905990252947385171978868415248459424483862958575388663425271090084418686914180217990783701764325901541978919391575523053908405724966291341110562176946194096294166786 (-180869776461112071/50000000000000000:ℚ) true)))

private theorem p489_packedTree0OK : p489_packedTree0.check p489_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def p489_packedTree1 : ScopedClippedTree 60 10 :=
  .split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141045272196584605335864121606143734529043277875787071755845553170818389672977638409646931818426189436064528713633912224863522056491497909340460364860917152383210796899131385838634382025730588253406059892537605782890973062160750652798450196140161 (-904438227774994791/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3136984269078440880667749513836979190214827508343366348790053142045632019066272119411166001403007243001832455632447050687751981508659130733781783690446039539009936671951220402186347475404158048996038174034823554162158323278856055144838557617033345 (-225817217650993129/62500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3143319820479206517881652910550821098586236918718319105765871498437776935906380303788124371667285352995890258579671567166870400216736848811495537821861923046930466852332315831650820312022268388436063158391137650756153016951060386674221555892846850 (-1810186312466227513/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141702826979233110025262450279661426558182014611887285410684396884874152539673691619299941753872321187716785349011062343054124146538387407217920514205576163611047342504019484427753537123466985239651094368990825030604827129173324537951900885025027 (-904627534677807353/250000000000000000:ℚ) true)))

private theorem p489_packedTree1OK : p489_packedTree1.check p489_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def p489_packedTree2 : ScopedClippedTree 60 10 :=
  .split 1 false p489_packedTree0 p489_packedTree1

private theorem p489_packedTree2OK : p489_packedTree2.check p489_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p489_packedTree0OK,p489_packedTree1OK⟩

private def p489_packedTree3 : ScopedClippedTree 60 10 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3142836102916577416569002833358203549069365225121489667182969200031781877482948648820648698606461833722822478880662282511692489431464255970079492838253496894443397281020645232986915576483385103672724008361440493130603239525622737951858422316576898 (-180990775943325861/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3143403379035068243832189614254229013630615269260078202181142629365818539702475744049528860259818091564290000305457544031577365686872834417619701466916603808850810746099867459423539412662077192398945754364047083670201173899641743975693116509175938 (-905117212193220099/250000000000000000:ℚ) true))

private theorem p489_packedTree3OK : p489_packedTree3.check p489_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p489_packedTree4 : ScopedClippedTree 60 10 :=
  .split 0 true p489_packedTree2 p489_packedTree3

private theorem p489_packedTree4OK : p489_packedTree4.check p489_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p489_packedTree2OK,p489_packedTree3OK⟩

private def p489_packedTree5 : ScopedClippedTree 60 10 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3130318260259276926682317025280586681019136929289426819405648930864215640870587050952147634451469564214195568089553202728413698618149241151148508712995797173820126996036171372428977961225190180512418121674836939055016298082217041565560658243584257 (-45067472896564216203/12500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3127581509179345059770088712533091237609059230336993834864555428139215770048754121762156398729474370921374689179335949932816995261736871144533545197096203816127466818948009623822825185291527517609218232509666348631705738750108140662460172707410050 (-1801122887782734189/500000000000000000:ℚ) true))

private theorem p489_packedTree5OK : p489_packedTree5.check p489_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p489_packedTree6 : ScopedClippedTree 60 10 :=
  .split 2 true p489_packedTree4 p489_packedTree5

private theorem p489_packedTree6OK : p489_packedTree6.check p489_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p489_packedTree4OK,p489_packedTree5OK⟩

private def p489_packedTree7 : ScopedClippedTree 60 10 :=
  .split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3136337966570147428007865664498613360477276380113465247287717316465389853415630767212645706082924867008671126360183560637910472928612451385887217456692095779546761924249989468383650174221957117102048144569076749292820817788843934746584446499045505 (-1806165562298206809/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3140880551402547224870401538892516150495076438383785427520266893013625194898372506289385483814805979541721009025414119017134049404850966909231773137068779806558935054195233958164127491651759008177242961093853684964512867687618329140775399619264775 (-1808781541160707007/500000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3127715911345257794332800634545845711337571662776871253043818920220723264601902671965256689146096808840353580313757034136019728134746985242898633934905433131014147850630180749996328254906032934629216927832609900175609839127912455245643929254592776 (-900600131661866499/250000000000000000:ℚ) true))

private theorem p489_packedTree7OK : p489_packedTree7.check p489_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p489_packedTree8 : ScopedClippedTree 60 10 :=
  .split 1 true p489_packedTree6 p489_packedTree7

private theorem p489_packedTree8OK : p489_packedTree8.check p489_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p489_packedTree6OK,p489_packedTree7OK⟩

private def p489_packedTree9 : ScopedClippedTree 60 10 :=
  .leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3135654963935542511809730195948128645677274064764720797554538468822673634047525268833087350466831979108965842189132447927057881903490818271871858605535846579679685964802756352477333169454569158194275986245534826745534209093959937298883768470176008 (-902886157313242683/250000000000000000:ℚ) true)

private theorem p489_packedTree9OK : p489_packedTree9.check p489_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def p489_packedTree10 : ScopedClippedTree 60 10 :=
  .split 2 false p489_packedTree8 p489_packedTree9

private theorem p489_packedTree10OK : p489_packedTree10.check p489_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p489_packedTree8OK,p489_packedTree9OK⟩

private theorem p489_tree_checked : p489_tree.check p489_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  rw [show p489_tree=p489_packedTree10 from rfl]
  exact p489_packedTree10OK

private theorem p489_numeric300PositiveNoncyclic303d100To76d25Off21MaxTeicagkgckaeGrouped4Support16 (p : ℝ) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p489_model.core.parameters p X p489_model.core.orders p489_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p489_model.core.signs i (p489_model.core.orders i 0))
    (bank : p489_tree.BanksSound p489_model p X ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false))
    (ranges : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains X p489_model.core.orders p489_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(303/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p489_model.core p (303/100:ℚ) (76/25:ℚ) (76/51:ℚ) supportGrid310SharedP76D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP76D25N64,p489_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p489_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p489_cap_checked,fun j => Fin.elim0 j⟩ ranges p489_tree bank p489_tree_checked

theorem exclude300PositiveNoncyclic303d100To76d25Off21MaxTeicagkgckaeGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (p489_model.core.parameters.k:ℝ) (p489_model.core.parameters.A:ℝ)
      (p489_model.core.parameters.d:ℝ) (pairOrbitRow P) p489_model.core.orders p489_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 2 1+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) p489_model.core.orders p489_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(303/100:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p489_model.core.parameters.A:ℝ)<3 := by
    change (((2488467/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p489_model.core.parameters.k := by
    change (1:ℝ)<(((110347/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p489_model.core.parameters.d := by
    change (0:ℝ)<(((695879/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p489_model.core.parameters.firstTail:ℝ)=(2514084260941/2000000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)=(2514084260941/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p489_model.core.parameters.firstTail:ℝ)+(p489_model.core.parameters.secondTail:ℝ)=(3592574387057/2500000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)+(((1799876243523/10000000000000:ℚ):ℚ):ℝ)=(3592574387057/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (303/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2514084260941/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(303/100:ℚ)) ⟨2514084260941, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3592574387057/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(303/100:ℚ)) ⟨3592574387057, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (25/51 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/203 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p489_model.core.signs i (p489_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p489_numeric300PositiveNoncyclic303d100To76d25Off21MaxTeicagkgckaeGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · intro region
    intro j
    let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
    change rowOk _
    fin_cases j
    · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
      have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
        congr 1
        funext i
        fin_cases i <;> decide +kernel
      rw [h]
      exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic303d100To76d25Off21MaxCoverTeicagkgckae {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (((110347/100000:ℚ):ℚ):ℝ) (((2488467/1000000:ℚ):ℚ):ℝ)
      (((695879/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 2 1+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic303d100To76d25Off21MaxTeicagkgckaeGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p491_supportWords : Array ℕ := #[988711145559864558532261053177733035882247810395088237184526655882556323901675922518803310772935214372766574828881002847128014527189769224378280040816363740945294665908386162531105621007387749614185106084720585434052455320585020674059540630475787325049284308297258211904658587992475313564761339769982752741048353938459744106548102268499484224750441036124356077715867447043609507813296369589877843041152439289900683,
  1072405984509837439233833895786489764027950618423192945312461392471738318577906944512362075460590185987172880812606745237215150906339783301950113787308287758740390079139052988842014135283943939610879226093208164721069348578114528622544179344722060132050503707568781875652126411803644018757557790629446144101511437223639856943474635941756224747786806502464027885125507168415003505756420477629063851106846493295150803,
  5672224632071651167141098765080768515072537755586690014738908635374685548595186869367445572277443089980576612589673526690487549645037902234822727619306402548980845476722577478778508713019298686214866935548464771889589392542596123745680351057526333539485022715325697250633490646905296045115248919754163880237250481130753630762386755071344638631626603588445864117273857484522992421668728781]

private def p491_model : ClippedChartReplay 64 47 9 0 where
  core := ⟨⟨(110347/100000:ℚ),(2488467/1000000:ℚ),(695879/1000000:ℚ),(514084260941/2000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP76D25N64 (by decide) (76/51:ℚ) p491_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1513101113/312500000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(119848647/25000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21557865867/625000000000:ℚ),(-6203669087/250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4981442061611/5000000000000:ℚ),(43168281231/1250000000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9926237989133/10000000000000:ℚ),(21557865867/625000000000:ℚ),(42743665433/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1513101113/312500000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9926237989133/10000000000000:ℚ),(1995360383/31250000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4854958073023/5000000000000:ℚ),(169652269819/1250000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(29977003729/2000000000000:ℚ)⟩]]
  bank := ![]

private def p491_tree : ScopedClippedTree 47 9 :=
  .split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141127111654975750810686271981154329561183639384505192281960026090662215306759387996442155921593959346424813301944042904449668382349031622814752743027173436266691301397929250850240442572673858095575366577601873292607773310323814377553129609445506 (-5652886022703402969/1562500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3140703328081448622017864314795888558633260063661743891130920953506230909936094155405243803666671924209861369396922176325237101697547806450376729786859812751013602073467253375335202336739854938607447705843208256099899949160781603153286672097378434 (-904339741882668651/250000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141992494903092690247869732469732484622116164230112668610851711876644668333679479962731168010700375187809922360179271903032334880639153598590128640024886242546602551589945716871342213178259613871085423106205104518433012286648708196077580904218754 (-1809421906706338683/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3136303219963689027931742269801641175600988181681837645070301702555206366223885225307209816191833413503366920822799415431712439471244958799866584777388719843332755185335264604355906537686265392403731542342469209349688351838948435579336946288226434 (-225768195990729471/62500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3139400721043212883652723780000956588681584662520182514333811891009840301526874934359488204144672988442423110510031870074389790029760358078030270381318646273274300282947914848632652810222175887937777382362214565652400404003349980558386776260759680 (-903964683025701987/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3134893143286585999393637419873346636229499224906130074729785641393622665884390191443247777486869864215259075929712627264918673579741546492554130863468177824794285388110782981200551169418993493813200029266957220289538202485151348683099071809343616 (-902666756090431563/250000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3129309150043813775945871586449154313284078695744566373977581724460812606851351844233152858015043523336971417936609870451674950441385021301317168064557433370236697244495250197307649159984805135437179684277160150661828030020667196976234843988504706 (-450529442317449189957/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3111027355894847674905087154568438790543406027129761272917139146011267961017150000191673154732509651256255963792051291994516547517369724513276632935454928320052732736790421375162475110532278795500814327292183667725689053961662875872144486866739330 (-895794802020331791/250000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3143620923005941125630672364432324000932758967835047694374618231928802841652945724416422198786284200469905158873663634304458702267955920594852376151901904666970124933451040363097363323052565472713857269460483608662393408342755018139066575979753602 (-1767929401245303/488281250000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3112557977770370208515596250655365914298065124787309148240546061541237763953109127583366622746746688968704956246004224735306518787017101866329252580916377281666746279789942755228368855210140703547654549492715906276537471817520676552979682438312066 (-896235525780436888083/250000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3117347409371443063502952395723971886989907972549207795815669218095077148968301629284389791874441920314717792308638217769090001836646155535875925638738769207171471446231898548353257875259900672808332252091762431958648657094097749851047925685735554 (-359045843132916912051/100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106682363083884944694595527639248617990976212494174573418821753030397960831122021834482057784950035514789746218126671286682662340619394383073159239585555347070792317284299899747059722810340456708476774326553854067022227576092837380993109684588672 (-44727185098218316587/12500000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107969888948852956646295642528844230567462272594544756424486740666604919150296457320395904124354821836664184728891170593393190155199942567200424908241981384002768248994338528782524120708164631448362990438101744246615208958521559878213980582703234 (-894914438694963978903/250000000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141530786997478687416017653711830120805365462918595025657946580619208249061730351688594179953188095258638147939044116543182430099761265506078125723965237577785821433407794921154129682333549517915655711738462757293383912744881259390253502626906242 (-1809156062587481757/500000000000000000:ℚ) true))

private theorem p491_cap_checked : ∀ j,ClippedCapPowers.Valid (p491_model.capPower j) (p491_model.caps j) (303/100:ℚ) := by
  decide +kernel

private def p491_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤47) (j : Fin n) :
    Fin 47 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p491_supportThrough32 : ∀ j : Fin 32,((p491_model.core.support (p491_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 32,((p491_model.core.support (p491_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p491_supportThrough47 : ∀ j : Fin 15,((p491_model.core.support (p491_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 15,((p491_model.core.support (p491_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p491_support_checked : ∀ j,((p491_model.core.support j).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p491_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p491_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h47 : j.val<47
  · let offset : Fin 15 := ⟨j.val-32,by omega⟩
    have atIndex : p491_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p491_supportThrough47 offset
    rwa [atIndex] at valid
  omega

private def p491_packedTree0 : ScopedClippedTree 47 9 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141127111654975750810686271981154329561183639384505192281960026090662215306759387996442155921593959346424813301944042904449668382349031622814752743027173436266691301397929250850240442572673858095575366577601873292607773310323814377553129609445506 (-5652886022703402969/1562500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3140703328081448622017864314795888558633260063661743891130920953506230909936094155405243803666671924209861369396922176325237101697547806450376729786859812751013602073467253375335202336739854938607447705843208256099899949160781603153286672097378434 (-904339741882668651/250000000000000000:ℚ) true))

private theorem p491_packedTree0OK : p491_packedTree0.check p491_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def p491_packedTree1 : ScopedClippedTree 47 9 :=
  .split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141992494903092690247869732469732484622116164230112668610851711876644668333679479962731168010700375187809922360179271903032334880639153598590128640024886242546602551589945716871342213178259613871085423106205104518433012286648708196077580904218754 (-1809421906706338683/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3136303219963689027931742269801641175600988181681837645070301702555206366223885225307209816191833413503366920822799415431712439471244958799866584777388719843332755185335264604355906537686265392403731542342469209349688351838948435579336946288226434 (-225768195990729471/62500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3139400721043212883652723780000956588681584662520182514333811891009840301526874934359488204144672988442423110510031870074389790029760358078030270381318646273274300282947914848632652810222175887937777382362214565652400404003349980558386776260759680 (-903964683025701987/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3134893143286585999393637419873346636229499224906130074729785641393622665884390191443247777486869864215259075929712627264918673579741546492554130863468177824794285388110782981200551169418993493813200029266957220289538202485151348683099071809343616 (-902666756090431563/250000000000000000:ℚ) true)))

private theorem p491_packedTree1OK : p491_packedTree1.check p491_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def p491_packedTree2 : ScopedClippedTree 47 9 :=
  .split 1 false p491_packedTree0 p491_packedTree1

private theorem p491_packedTree2OK : p491_packedTree2.check p491_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p491_packedTree0OK,p491_packedTree1OK⟩

private def p491_packedTree3 : ScopedClippedTree 47 9 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3129309150043813775945871586449154313284078695744566373977581724460812606851351844233152858015043523336971417936609870451674950441385021301317168064557433370236697244495250197307649159984805135437179684277160150661828030020667196976234843988504706 (-450529442317449189957/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3111027355894847674905087154568438790543406027129761272917139146011267961017150000191673154732509651256255963792051291994516547517369724513276632935454928320052732736790421375162475110532278795500814327292183667725689053961662875872144486866739330 (-895794802020331791/250000000000000000:ℚ) true))

private theorem p491_packedTree3OK : p491_packedTree3.check p491_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p491_packedTree4 : ScopedClippedTree 47 9 :=
  .split 0 true p491_packedTree2 p491_packedTree3

private theorem p491_packedTree4OK : p491_packedTree4.check p491_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p491_packedTree2OK,p491_packedTree3OK⟩

private def p491_packedTree5 : ScopedClippedTree 47 9 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3143620923005941125630672364432324000932758967835047694374618231928802841652945724416422198786284200469905158873663634304458702267955920594852376151901904666970124933451040363097363323052565472713857269460483608662393408342755018139066575979753602 (-1767929401245303/488281250000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3112557977770370208515596250655365914298065124787309148240546061541237763953109127583366622746746688968704956246004224735306518787017101866329252580916377281666746279789942755228368855210140703547654549492715906276537471817520676552979682438312066 (-896235525780436888083/250000000000000000000:ℚ) true))

private theorem p491_packedTree5OK : p491_packedTree5.check p491_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p491_packedTree6 : ScopedClippedTree 47 9 :=
  .split 2 true p491_packedTree4 p491_packedTree5

private theorem p491_packedTree6OK : p491_packedTree6.check p491_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p491_packedTree4OK,p491_packedTree5OK⟩

private def p491_packedTree7 : ScopedClippedTree 47 9 :=
  .split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3117347409371443063502952395723971886989907972549207795815669218095077148968301629284389791874441920314717792308638217769090001836646155535875925638738769207171471446231898548353257875259900672808332252091762431958648657094097749851047925685735554 (-359045843132916912051/100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106682363083884944694595527639248617990976212494174573418821753030397960831122021834482057784950035514789746218126671286682662340619394383073159239585555347070792317284299899747059722810340456708476774326553854067022227576092837380993109684588672 (-44727185098218316587/12500000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107969888948852956646295642528844230567462272594544756424486740666604919150296457320395904124354821836664184728891170593393190155199942567200424908241981384002768248994338528782524120708164631448362990438101744246615208958521559878213980582703234 (-894914438694963978903/250000000000000000000:ℚ) true))

private theorem p491_packedTree7OK : p491_packedTree7.check p491_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p491_packedTree8 : ScopedClippedTree 47 9 :=
  .split 1 true p491_packedTree6 p491_packedTree7

private theorem p491_packedTree8OK : p491_packedTree8.check p491_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p491_packedTree6OK,p491_packedTree7OK⟩

private def p491_packedTree9 : ScopedClippedTree 47 9 :=
  .leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141530786997478687416017653711830120805365462918595025657946580619208249061730351688594179953188095258638147939044116543182430099761265506078125723965237577785821433407794921154129682333549517915655711738462757293383912744881259390253502626906242 (-1809156062587481757/500000000000000000:ℚ) true)

private theorem p491_packedTree9OK : p491_packedTree9.check p491_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def p491_packedTree10 : ScopedClippedTree 47 9 :=
  .split 2 false p491_packedTree8 p491_packedTree9

private theorem p491_packedTree10OK : p491_packedTree10.check p491_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p491_packedTree8OK,p491_packedTree9OK⟩

private theorem p491_tree_checked : p491_tree.check p491_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  rw [show p491_tree=p491_packedTree10 from rfl]
  exact p491_packedTree10OK

private theorem p491_numeric300PositiveNoncyclic303d100To76d25Diag2MinTeicagkgckaeGrouped4Support16 (p : ℝ) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p491_model.core.parameters p X p491_model.core.orders p491_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p491_model.core.signs i (p491_model.core.orders i 0))
    (bank : p491_tree.BanksSound p491_model p X ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false))
    (ranges : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains X p491_model.core.orders p491_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(303/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p491_model.core p (303/100:ℚ) (76/25:ℚ) (76/51:ℚ) supportGrid310SharedP76D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP76D25N64,p491_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p491_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p491_cap_checked,fun j => Fin.elim0 j⟩ ranges p491_tree bank p491_tree_checked

theorem exclude300PositiveNoncyclic303d100To76d25Diag2MinTeicagkgckaeGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (p491_model.core.parameters.k:ℝ) (p491_model.core.parameters.A:ℝ)
      (p491_model.core.parameters.d:ℝ) (pairOrbitRow P) p491_model.core.orders p491_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 2 2+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) p491_model.core.orders p491_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(303/100:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p491_model.core.parameters.A:ℝ)<3 := by
    change (((2488467/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p491_model.core.parameters.k := by
    change (1:ℝ)<(((110347/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p491_model.core.parameters.d := by
    change (0:ℝ)<(((695879/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p491_model.core.parameters.firstTail:ℝ)=(2514084260941/2000000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)=(2514084260941/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p491_model.core.parameters.firstTail:ℝ)+(p491_model.core.parameters.secondTail:ℝ)=(3592574387057/2500000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)+(((1799876243523/10000000000000:ℚ):ℚ):ℝ)=(3592574387057/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (303/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2514084260941/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(303/100:ℚ)) ⟨2514084260941, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3592574387057/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(303/100:ℚ)) ⟨3592574387057, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (25/51 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/203 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p491_model.core.signs i (p491_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p491_numeric300PositiveNoncyclic303d100To76d25Diag2MinTeicagkgckaeGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · intro region
    intro j
    let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
    change rowOk _
    fin_cases j
    · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
      have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
        congr 1
        funext i
        fin_cases i <;> decide +kernel
      rw [h]
      exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic303d100To76d25Diag2MinCoverTeicagkgckae {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (((110347/100000:ℚ):ℚ):ℝ) (((2488467/1000000:ℚ):ℚ):ℝ)
      (((695879/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 2 2+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic303d100To76d25Diag2MinTeicagkgckaeGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.Threshold

theorem solution {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (((110347/100000:ℚ):ℚ):ℝ) (((2488467/1000000:ℚ):ℚ):ℝ)
      (((695879/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (start : (tailRatioRanges (1:ℚ)).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (confined : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) :
    0≤(41/50 : ℝ)*(pairOrbitRow P) 0 0+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(-41/50 : ℝ)*(pairOrbitRow P) 0 0+(-279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(-41/50 : ℝ)*(pairOrbitRow P) 0 2+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(41/50 : ℝ)*(pairOrbitRow P) 2 0+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(-41/50 : ℝ)*(pairOrbitRow P) 2 1+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(41/50 : ℝ)*(pairOrbitRow P) 2 2+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
  have bdiag0_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 0 0+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic303d100To76d25Diag0MinCover P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) start
  have bdiag0_max : 0≤(-41/50 : ℝ)*(pairOrbitRow P) 0 0+(-279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic303d100To76d25Diag0MaxCoverTeicagkgckae P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff02_max : 0≤(-41/50 : ℝ)*(pairOrbitRow P) 0 2+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic303d100To76d25Off02MaxCoverTeicagkgckae P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff20_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 2 0+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic303d100To76d25Off20MinCoverTeicagkgckae P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff21_max : 0≤(-41/50 : ℝ)*(pairOrbitRow P) 2 1+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic303d100To76d25Off21MaxCoverTeicagkgckae P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have bdiag2_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 2 2+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic303d100To76d25Diag2MinCoverTeicagkgckae P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  exact ⟨bdiag0_min, bdiag0_max, boff02_max, boff20_min, boff21_max, bdiag2_min⟩

#print axioms solution
