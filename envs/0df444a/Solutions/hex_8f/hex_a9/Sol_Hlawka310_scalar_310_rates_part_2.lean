-- Prove2me | solution 1 for Hlawka310.scalar_310_rates_part_2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:47:59.036518+00:00
-- url     : https://prove2.me/submissions/7844327d-0697-4e69-86b0-636bf73d5cf0

import Definitions.hex_2f.hex_03.Def_Hlawka310ClippedReplayCore
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Definitions.hex_f6.hex_24.Def_Hlawka310RealMissionGeometry

set_option Elab.async false
open scoped BigOperators
section

open HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal









noncomputable def cyclicExponentRateA (p t : ℝ) : ℝ :=
  p * (t ^ p * Real.log t) / (t ^ p + 2) - Real.log (t ^ p + 2)

noncomputable def cyclicExponentRateB (p t : ℝ) : ℝ :=
  p * (2 * (|1-t| ^ p * Real.log |1-t|) + 2 ^ p * Real.log 2) /
    (2 * |1-t| ^ p + 2 ^ p) - Real.log (2 * |1-t| ^ p + 2 ^ p)

noncomputable def normalizedCyclicB (p t : ℝ) : ℝ := cyclicB p t / cyclicA p t

noncomputable def normalizedCyclicC (p t : ℝ) : ℝ := (3:ℝ)^(1/p)*|2-t|/3/cyclicA p t

noncomputable def scaledCyclicExponentRate (p t : ℝ) : ℝ :=
  let b := normalizedCyclicB p t
  let c := normalizedCyclicC p t
  let u := cyclicExponentRateA p t
  let v := cyclicExponentRateB p t
  (c*(Real.log 3+u)*(2-b)+(1-c)*b*(v-u))/(2-b)^2




noncomputable def scaledEnvelopeExponentRate (p q s : ℝ) : ℝ :=
  let M := (1+q^p)/2
  let m := scalarEnvelopeRoot p q
  let rate := (p*(q^p*Real.log q)-s*q^(p-1))/(2*M)-Real.log M
  (s*(1-m)+(1-q)*m*rate)/(2*(1-m)^2)




end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false


private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos


private theorem le_ceilDiv_mul (a b : ℕ) (hb : 0<b) : a≤ceilDiv a b*b := by
  have h₁ := Nat.mod_lt (a+b-1) hb
  have h₂ := Nat.mod_add_div' (a+b-1) b
  unfold ceilDiv
  omega

private theorem floorDiv_real (a b : ℕ) (hb : 0<b) :
    ((a/b:ℕ):ℝ)≤(a:ℝ)/b := by
  rw [le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceilDiv_real (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤(ceilDiv a b:ℝ) := by
  rw [div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast le_ceilDiv_mul a b hb


private theorem scaledFloor (a b : ℕ) (hb : 0<b) :
    logScaled (a*logScale/b)≤(a:ℝ)/b := by
  calc
    _ ≤ (((a*logScale:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*logScale) b hb) logScale_real_pos.le
    _ = _ := by push_cast; field_simp [logScale_real_pos.ne']

private theorem scaledCeil (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤logScaled (ceilDiv (a*logScale) b) := by
  calc
    _ = (((a*logScale:ℕ):ℝ)/b)/logScale := by
      push_cast
      field_simp [logScale_real_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*logScale) b hb) logScale_real_pos.le

private theorem scaledFloorMul (a b : ℕ) :
    logScaled (a*b/logScale)≤logScaled a*logScaled b := by
  calc
    _ ≤ (((a*b:ℕ):ℝ)/logScale)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem scaledCeilMul (a b : ℕ) :
    logScaled a*logScaled b≤logScaled (ceilDiv (a*b) logScale) := by
  calc
    _ = (((a*b:ℕ):ℝ)/logScale)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le



private theorem lowerLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : logScaled a≤r) (hb : logScaled b≤r^2) (j : ℕ) :
    logScaled (lowerLogPower a b j)≤r^(2*j+1) := by
  induction j with
  | zero => simpa [lowerLogPower] using ha
  | succ j ih =>
    rw [lowerLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (scaledFloorMul _ _).trans (mul_le_mul ih hb (by positivity) (by positivity))

private theorem upperLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : r≤logScaled a) (hb : r^2≤logScaled b) (j : ℕ) :
    r^(2*j+1)≤logScaled (upperLogPower a b j) := by
  induction j with
  | zero => simpa [upperLogPower] using ha
  | succ j ih =>
    rw [upperLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (mul_le_mul ih hb (by positivity) (by positivity)).trans (scaledCeilMul _ _)

private theorem logTerm_floor (a b : ℕ) (hb : 0<b) :
    logScaled (2*a/b)≤2*logScaled a/b := by
  calc
    _ ≤ (((2*a:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (2*a) b hb) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem logTerm_ceil (m a b : ℕ) (hb : 0<b) :
    (m:ℝ)*logScaled a/b≤logScaled (ceilDiv (m*a) b) := by
  calc
    _ = (((m*a:ℕ):ℝ)/b)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (m*a) b hb) logScale_real_pos.le


theorem normalizedLogBoundsWithTerms_sound (n a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBoundsWithTerms n a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBoundsWithTerms n a b).2 := by
  let r := ((a-b:ℕ):ℝ)/((a+b:ℕ):ℝ)
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let ls := lo*lo/logScale
  let us := ceilDiv (hi*hi) logScale
  have hab_pos : 0<a+b := by omega
  have hr : 0≤r := by dsimp [r]; positivity
  have hA : (a:ℝ)≤2*(b:ℝ) := by exact_mod_cast hab
  have hB : (0:ℝ)<b := by exact_mod_cast hb
  have hA₀ : 0<(a:ℝ) := by exact_mod_cast (hb.trans_le hba)
  have hr₃ : r≤1/3 := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add,div_le_iff₀ (add_pos hA₀ hB)]
    linarith only [hA]
  have hr₁ : r<1 := hr₃.trans_lt (by norm_num)
  have hratio : (1+r)/(1-r)=(a:ℝ)/b := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add]
    field_simp [hB.ne']
    <;> ring
  have hlo : logScaled lo≤r := scaledFloor _ _ hab_pos
  have hhi : r≤logScaled hi := scaledCeil _ _ hab_pos
  have hls : logScaled ls≤r^2 := by
    rw [pow_two]
    exact (scaledFloorMul lo lo).trans (mul_le_mul hlo hlo (by positivity) hr)
  have hus : r^2≤logScaled us := by
    rw [pow_two]
    exact (mul_le_mul hhi hhi hr (by positivity)).trans (scaledCeilMul hi hi)
  have hLo (j : ℕ) : logScaled (2*lowerLogPower lo ls j/(2*j+1))≤
      2*(r^(2*j+1))/((2*j+1:ℕ):ℝ) := by
    exact (logTerm_floor _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lowerLogPower_sound hr hlo hls j)
        (by norm_num)) (by positivity))
  have hHi (j : ℕ) : 2*(r^(2*j+1))/((2*j+1:ℕ):ℝ)≤
      logScaled (ceilDiv (2*upperLogPower hi us j) (2*j+1)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus j) (by norm_num)) (by positivity)).trans ?_
    exact logTerm_ceil 2 _ _ (by omega)
  have hmainder : 2*(r^(2*n+1)/(1-r^2))≤logScaled (ceilDiv (9*upperLogPower hi us n) 4) := by
    have hrsq : r^2≤(1/3:ℝ)^2 := by gcongr
    have hn : 0<1-r^2 := by linarith only [hrsq]
    have hp : 0≤r^(2*n+1) := pow_nonneg hr _
    have hf : (2:ℝ)/(1-r^2)≤9/4 := by
      rw [div_le_iff₀ hn]
      linarith only [hrsq]
    have hrat : 2*(r^(2*n+1)/(1-r^2)) ≤ 9*r^(2*n+1)/4 := by
      calc
        _ = (2/(1-r^2))*r^(2*n+1) := by ring
        _ ≤ (9/4)*r^(2*n+1) := mul_le_mul_of_nonneg_right hf hp
        _ = _ := by ring
    refine hrat.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus n) (by norm_num)) (by norm_num)).trans ?_)
    exact logTerm_ceil 9 _ 4 (by decide)
  have C₁ := Real.sum_range_le_log_div hr hr₁ n
  have C₂ := Real.log_div_le_sum_range_add hr hr₁ n
  rw [hratio] at C₁ C₂
  have H₁ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hLo j
  have H₂ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hHi j
  simp only [logScaled,← Finset.sum_div,← Nat.cast_sum] at H₁ H₂
  push_cast at H₁ H₂
  have C (j : ℕ) : 2*r^(2*j+1)/(2*(j:ℝ)+1)=2*(r^(2*j+1)/(2*(j:ℝ)+1)) := by ring
  simp_rw [C,← Finset.mul_sum] at H₁ H₂
  constructor
  · change logScaled (∑ j ∈ Finset.range n,2*lowerLogPower lo ls j/(2*j+1))≤_
    simp only [logScaled,Nat.cast_sum]
    linarith only [H₁,C₁]
  · change _≤logScaled ((∑ j ∈ Finset.range n,ceilDiv (2*upperLogPower hi us j) (2*j+1))+
        ceilDiv (9*upperLogPower hi us n) 4)
    simp only [logScaled,Nat.cast_add,add_div,Nat.cast_sum] at hmainder ⊢
    linarith only [H₂,C₂,hmainder]


theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab


end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false






private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel


private theorem LogWitness.real_eq {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (x:ℝ)=(a.num:ℝ)/a.den*(2:ℝ)^a.shift := by
  rw [ha.2.2.2]
  simp [LogWitness.rational]

theorem LogWitness.real_pos {a : LogWitness} {x : ℚ} (ha : a.Valid x) : 0<(x:ℝ) := by
  rw [LogWitness.real_eq ha]
  have hn : 0<a.num := ha.1.trans_le ha.2.1
  have hn' : 0<(a.num:ℝ) := by exact_mod_cast hn
  have hd' : 0<(a.den:ℝ) := by exact_mod_cast ha.1
  exact mul_pos (div_pos hn' hd') (zpow_pos (by norm_num) _)

theorem LogWitness.sound {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (a.bounds.1:ℝ)/logScale≤Real.log (x:ℝ) ∧
      Real.log (x:ℝ)≤(a.bounds.2:ℝ)/logScale := by
  have hb := normalizedLogBounds_sound a.num a.den ha.1 ha.2.1 ha.2.2.1
  have ht := normalizedLogBounds_sound 2 1 (by decide) (by decide) (by decide)
  rw [exact_log_two_bounds] at ht
  norm_num at ht
  have hn : (0:ℝ)<a.num := by exact_mod_cast (ha.1.trans_le ha.2.1)
  have hd : (0:ℝ)<a.den := by exact_mod_cast ha.1
  rw [LogWitness.real_eq ha,Real.log_mul (div_pos hn hd).ne' (zpow_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.log_zpow]
  by_cases h : 0≤a.shift
  · rw [LogWitness.bounds,if_pos h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (0:ℝ)≤a.shift := by exact_mod_cast h
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonneg_left ht.1 hE),
      add_le_add hb.2 (mul_le_mul_of_nonneg_left ht.2 hE)⟩
  · rw [LogWitness.bounds,if_neg h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (a.shift:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonpos_left ht.2 hE),
      add_le_add hb.2 (mul_le_mul_of_nonpos_left ht.1 hE)⟩

private theorem scale_pos : (0:ℝ)<logScale := by norm_num [logScale]

theorem rational_rpow_upper {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (p:ℚ)*(a.bounds.2:ℚ)≤(b.bounds.1:ℚ)) :
    (x:ℝ)^(p:ℝ)≤(y:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (p:ℝ)*(a.bounds.2:ℝ)≤(b.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _) (LogWitness.real_pos hb)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((mul_le_mul_of_nonneg_left (LogWitness.sound ha).2 hp').trans hs).trans (LogWitness.sound hb).1

theorem rational_rpow_lower {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (b.bounds.2:ℚ)≤(p:ℚ)*(a.bounds.1:ℚ)) :
    (y:ℝ)≤(x:ℝ)^(p:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (b.bounds.2:ℝ)≤(p:ℝ)*(a.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (LogWitness.real_pos hb) (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((LogWitness.sound hb).2.trans hs).trans (mul_le_mul_of_nonneg_left (LogWitness.sound ha).1 hp')


end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false






theorem RatInterval.contains_scale {x : ℝ} {I : RatInterval} (h : I.Contains x) (b : ℚ) :
    (I.scale b).Contains ((b:ℝ)*x) := by
  unfold RatInterval.Contains RatInterval.scale
  by_cases H : 0≤b
  · rw [if_pos H]
    have H' : (0:ℝ)≤b := by exact_mod_cast H
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left h.1 H',mul_le_mul_of_nonneg_left h.2 H'⟩
  · rw [if_neg H]
    have H' : (b:ℝ)≤0 := by exact_mod_cast (le_of_not_ge H)
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left h.2 H',mul_le_mul_of_nonpos_left h.1 H'⟩








end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false





theorem PowerIntervalCertificate.sound {c : PowerIntervalCertificate} {x lo hi : ℚ}
    (hc : c.Valid x lo hi) (hlo : 0<lo) {q : ℝ} (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
    c.values.Contains ((x:ℝ)^q) := by
  have hLo : (0:ℝ)<lo := by exact_mod_cast hlo
  have hq := hLo.trans_le hl
  have hHi : (0:ℝ)<hi := hq.trans_le hh
  by_cases hzero : x=0
  · rw [PowerIntervalCertificate.Valid,if_pos hzero] at hc
    rw [hzero,Rat.cast_zero,Real.zero_rpow hq.ne']
    exact ⟨by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩
  rw [PowerIntervalCertificate.Valid,if_neg hzero] at hc
  obtain ⟨ha,hb,hhigh,hlow⟩ := hc
  have hpos := LogWitness.real_pos ha
  have hplo : 0≤lowerPowerExponent x lo hi := by
    unfold lowerPowerExponent
    split
    · exact_mod_cast hHi.le
    · exact hlo.le
  have hphi : 0≤upperPowerExponent x lo hi := by
    unfold upperPowerExponent
    split
    · exact hlo.le
    · exact_mod_cast hHi.le
  have hleft : (x:ℝ)^((lowerPowerExponent x lo hi):ℝ)≤(x:ℝ)^q := by
    unfold lowerPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hq.le hh
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hl
  have hright : (x:ℝ)^q≤(x:ℝ)^((upperPowerExponent x lo hi):ℝ) := by
    unfold upperPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hLo.le hl
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hh
  refine ⟨?_,hright.trans (rational_rpow_upper _ _ ha hb hphi hhigh)⟩
  rcases hlow with h | ⟨h,test⟩
  · exact (show (c.values.lo:ℝ)≤0 by exact_mod_cast h).trans (Real.rpow_nonneg hpos.le _)
  · exact (rational_rpow_lower _ _ ha h hplo test).trans hleft










end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false



theorem RatInterval.contains_add {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [RatInterval.add,RatInterval.Contains,Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem RatInterval.contains_sub {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.sub b).Contains (x-y) := by
  simp only [RatInterval.sub,RatInterval.Contains,Rat.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩







theorem RatInterval.contains_mul {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.mul b).Contains (x*y) := by
  have lo := RatInterval.contains_scale hb a.lo
  have hi := RatInterval.contains_scale hb a.hi
  simp only [RatInterval.mul,RatInterval.Contains,Rat.cast_min,Rat.cast_max] at ⊢
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (lo.1.trans (mul_le_mul_of_nonneg_right ha.1 hy)),
      (mul_le_mul_of_nonneg_right ha.2 hy).trans (hi.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (hi.1.trans (mul_le_mul_of_nonpos_right ha.2 hy)),
      (mul_le_mul_of_nonpos_right ha.1 hy).trans (lo.2.trans (le_max_left _ _))⟩

theorem RatInterval.contains_reciprocal {a : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : 0<a.lo) : a.reciprocal.Contains (1/x) := by
  have h₁' : (0:ℝ)<a.lo := by exact_mod_cast h₁
  simp only [RatInterval.reciprocal,RatInterval.Contains,Rat.cast_div,Rat.cast_one]
  exact ⟨one_div_le_one_div_of_le (h₁'.trans_le ha.1) ha.2,one_div_le_one_div_of_le h₁' ha.1⟩


theorem RatInterval.contains_divPos {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (hn : 0<b.lo) :
    (a.divPos b).Contains (x/y) := by
  simpa only [RatInterval.divPos,div_eq_mul_inv,one_mul] using
    RatInterval.contains_mul ha (RatInterval.contains_reciprocal hb hn)


theorem RatInterval.contains_of_endpoints {a b : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : b.lo≤a.lo) (h₂ : a.hi≤b.hi) : b.Contains x := by
  exact ⟨(by exact_mod_cast h₁ : (b.lo:ℝ)≤a.lo).trans ha.1,
    ha.2.trans (by exact_mod_cast h₂)⟩

theorem RatInterval.contains_rpow_of_certificates {a exponent : RatInterval} {x q : ℝ}
    (ha : a.Contains x) (he : exponent.Contains q) (hX : 0≤a.lo) (hE : 0<exponent.lo)
    {left right : PowerIntervalCertificate}
    (hl : left.Valid a.lo exponent.lo exponent.hi) (hr : right.Valid a.hi exponent.lo exponent.hi) :
    (⟨left.values.lo,right.values.hi⟩ : RatInterval).Contains (x^q) := by
  have h0 : (0:ℝ)≤a.lo := by exact_mod_cast hX
  have h1 : (0:ℝ)<exponent.lo := by exact_mod_cast hE
  have hq : 0≤q := h1.le.trans he.1
  have hl' := PowerIntervalCertificate.sound hl hE he.1 he.2
  have hr' := PowerIntervalCertificate.sound hr hE he.1 he.2
  exact ⟨hl'.1.trans (Real.rpow_le_rpow h0 ha.1 hq),
    (Real.rpow_le_rpow (h0.trans ha.1) ha.2 hq).trans hr'.2⟩


end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

theorem RatInterval.contains_log_of_witnesses {a out : RatInterval} {x : ℝ}
    (h : a.Contains x) (wLo wHi : LogWitness) (hLo : wLo.Valid a.lo) (hHi : wHi.Valid a.hi)
    (bLo : out.lo ≤ (wLo.bounds.1:ℚ)/logScale)
    (bHi : (wHi.bounds.2:ℚ)/logScale ≤ out.hi) : out.Contains (Real.log x) := by
  have hPos : 0<x := (LogWitness.real_pos hLo).trans_le h.1
  have hlo : (out.lo:ℝ) ≤ (wLo.bounds.1:ℝ)/logScale := by exact_mod_cast bLo
  have hhi : (wHi.bounds.2:ℝ)/logScale ≤ (out.hi:ℝ) := by exact_mod_cast bHi
  exact ⟨hlo.trans ((LogWitness.sound hLo).1.trans (Real.log_le_log (LogWitness.real_pos hLo) h.1)),
    (Real.log_le_log hPos h.2).trans ((LogWitness.sound hHi).2.trans hhi)⟩

end HlawkaSchatten.Threshold
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem lower310RateCell22 (p : ℝ) (ha : (1013/320 : ℝ)≤p) (hb : p≤(2027/640 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(1013/320:ℚ), (2027/640:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(640/2027:ℚ), (320/1013:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(210/31403:ℚ), (430/62837:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(200617775371/10000000000000:ℚ), (102646529911/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(3912583470089/5000000000000:ℚ), (7829842224629/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(5937747003801/10000000000000:ℚ), (5939274127747/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5937747003801,5939274127747)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5937747003801,5939274127747)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(6374132139/2500000000000:ℚ), (1598234707/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (25496528556,25571755312)) (right:=powerIntervalFromScaled (607/4000:ℚ) (25496528556,25571755312)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(89732151315473/10000000000000:ℚ), (89829387692299/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (89732151315473,89829387692299)) (right:=powerIntervalFromScaled (2:ℚ) (89732151315473,89829387692299)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(1149778825051/2500000000000:ℚ), (4609585502949/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3912583470089/5000000000000:ℚ) (4599115300204,4600877961556)) (right:=powerIntervalFromScaled (7829842224629/10000000000000:ℚ) (4607823805931,4609585502949)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(25937747003801/10000000000000:ℚ), (25939274127747/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(6374132139/1250000000000:ℚ), (1598234707/312500000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(17956628874517/2000000000000:ℚ), (89880531202923/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(3649778825051/2500000000000:ℚ), (14609585502949/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(3649778825051/5000000000000:ℚ), (292191710059/400000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(3377800224879/2500000000000:ℚ), (6756729635699/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25937747003801/10000000000000:ℚ) (13511200899516,13513207948369)) (right:=powerIntervalFromScaled (25939274127747/10000000000000:ℚ) (13511452061246,13513459271398)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(1999674865323/1000000000000:ℚ), (10005220619069/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17956628874517/2000000000000:ℚ) (19996748653230,20003589625136)) (right:=powerIntervalFromScaled (89880531202923/10000000000000:ℚ) (20003594543471,20010441238138)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9053495332979/10000000000000:ℚ), (565999321291/625000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3649778825051/5000000000000:ℚ) (9053495332979,9053939461750)) (right:=powerIntervalFromScaled (292191710059/400000000000:ℚ) (9055545923093,9055989140656)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(115606667187/78125000000:ℚ), (14810261047081/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(1414637260061/1000000000000:ℚ), (707439741009/500000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14146372600610,14148794820180)) (right:=powerIntervalFromScaled (3:ℚ) (14146372600610,14148794820180)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(254579447543/156250000000:ℚ), (16295874434143/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(21724112857/40000000000:ℚ), (1086391628943/2000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(4018977010383/10000000000000:ℚ), (4020337041181/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5189738952919/10000000000000:ℚ), (40643332813/78125000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(59000678709/625000000000:ℚ), (946504667021/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-977484995423/10000000000000:ℚ), (-977233661553/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-1547939129471/5000000000000:ℚ), (-3093555309853/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-298395062849/2500000000000:ℚ), (-1192614448121/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(1191392784987/1250000000000:ℚ), (2382932756909/2500000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨25937747003801, 20000000000000, 1⟩ ⟨25939274127747, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-1340663909879/1250000000000:ℚ), (-10723756728017/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-12054019447/2500000000000:ℚ), (-4807423617/1000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-12054019447/1250000000000:ℚ), (-4807423617/500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(31098793844947/5000000000000:ℚ), (62264986810349/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(31050577767159/5000000000000:ℚ), (62168838338009/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(7863558819533/400000000000:ℚ), (196900367673663/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(21872252851341/10000000000000:ℚ), (10965330355137/5000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(4389624325663/2000000000000:ℚ), (4391792528881/2000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨17956628874517, 16000000000000, 3⟩ ⟨89880531202923, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-10838724133/1250000000000:ℚ), (-17460918041/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(260811607649/10000000000000:ℚ), (52473231733/2000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(52409792759/5000000000000:ℚ), (26370009651/2500000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(54398628599/10000000000000:ℚ), (54874372021/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(5979662958819/10000000000000:ℚ), (5981022989617/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8848497991303/10000000000000:ℚ), (8858051180483/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10637046934953/10000000000000:ℚ), (10707850360991/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(2353047210933/2500000000000:ℚ), (4742534326531/5000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9466587472331/10000000000000:ℚ), (9539943025083/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(336667379993/1250000000000:ℚ), (8457628171/31250000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(4372249118327/1250000000000:ℚ), (4427563186253/1250000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-1226200112937/5000000000000:ℚ), (-489285466611/2000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨3912583470089, 2500000000000, -1⟩ ⟨7829842224629, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-565227426431/5000000000000:ℚ), (-1125140137829/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-3580362479299/10000000000000:ℚ), (-1780885874407/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(693/320:ℚ), (1387/640:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(1469334563519/2500000000000:ℚ), (5887201007001/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3912583470089/5000000000000:ℚ) (5877338254076,5879590808387)) (right:=powerIntervalFromScaled (7829842224629/10000000000000:ℚ) (5884951029329,5887201007001)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(4408003690557/2500000000000:ℚ), (17661603021003/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-10620982750151/5000000000000:ℚ), (-10596893255521/5000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(3649778825051/2500000000000:ℚ), (292191710059/200000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-909385819941/625000000000:ℚ), (-1813345979833/1250000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-1573856712761/5000000000000:ℚ), (-3140544189707/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨3649778825051, 2500000000000, -1⟩ ⟨292191710059, 200000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-11409628929349/10000000000000:ℚ), (-5679527206571/5000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(177002036127/625000000000:ℚ), (2839514001063/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(2170157775371/10000000000000:ℚ), (1087416529911/5000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(982375664557/5000000000000:ℚ), (1969526457249/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-3595450567/16000000000:ℚ), (-2231771725569/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(584875973657/10000000000000:ℚ), (303871137747/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(17823130051/2000000000000:ℚ), (8958710847/1000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(17823130051/1000000000000:ℚ), (8958710847/500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(32642864785219/10000000000000:ℚ), (8524628863659/2500000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (3912583470089/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14810261047081/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(565999321291/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (4372249118327/1250000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(8524628863659/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(3912583470089/5000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14810261047081/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (565999321291/625000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(4372249118327/1250000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (8524628863659/2500000000000 : ℝ)≤(4372249118327/1250000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell23 (p : ℝ) (ha : (2027/640 : ℝ)≤p) (hb : p≤(507/160 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(2027/640:ℚ), (507/160:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(160/507:ℚ), (640/2027:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(430/62837:ℚ), (110/15717:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(205293059821/10000000000000:ℚ), (209963733537/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(7820496266463/10000000000000:ℚ), (7825166940179/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(2968110136259/5000000000000:ℚ), (1484436750951/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5936220272518,5937747003804)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5936220272518,5937747003804)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(794422597/312500000000:ℚ), (25496528559/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (25421523104,25496528559)) (right:=powerIntervalFromScaled (607/4000:ℚ) (25421523104,25496528559)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(11228673461537/1250000000000:ℚ), (89926729437297/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (89829387692296,89926729437297)) (right:=powerIntervalFromScaled (2:ℚ) (89829387692296,89926729437297)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(1147165924177/2500000000000:ℚ), (4599115300209/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7820496266463/10000000000000:ℚ) (4588663696708,4590426634781)) (right:=powerIntervalFromScaled (7825166940179/10000000000000:ℚ) (4597353314156,4599115300209)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(12968110136259/5000000000000:ℚ), (6484436750951/2500000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(794422597/156250000000:ℚ), (25496528559/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(11235028842313/1250000000000:ℚ), (17995544498883/2000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(3647165924177/2500000000000:ℚ), (14599115300209/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(3647165924177/5000000000000:ℚ), (1459911530021/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(6754472590727/5000000000000:ℚ), (13511200899519/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12968110136259/5000000000000:ℚ) (13508945181454,13510949792254)) (right:=powerIntervalFromScaled (6484436750951/2500000000000:ℚ) (13509196127660,13511200899519)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(799869433767/400000000000:ℚ), (20010421629691/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11235028842313/1250000000000:ℚ) (19996735844175,20003573429879)) (right:=powerIntervalFromScaled (17995544498883/2000000000000:ℚ) (20003578326900,20010421629691)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(4525946210231/5000000000000:ℚ), (9054383174277/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3647165924177/5000000000000:ℚ) (9051892420462,9052337041995)) (right:=powerIntervalFromScaled (1459911530021/2000000000000:ℚ) (9053939461748,9054383174277)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14800117319613/10000000000000:ℚ), (14812719543169/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(14143953183881/10000000000000:ℚ), (14146372600613/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14143953183881,14146372600613)) (right:=powerIntervalFromScaled (3:ℚ) (14143953183881,14146372600613)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(8145149039767/5000000000000:ℚ), (16293084642757/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(1357524839961/2500000000000:ℚ), (5431028214253/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(200948065247/500000000000:ℚ), (2010159987069/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5187280456831/10000000000000:ℚ), (5199882680387/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(945616825723/10000000000000:ℚ), (474053789769/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-195446732311/2000000000000:ℚ), (-976982392309/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-3096609165053/10000000000000:ℚ), (-3094286420641/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1193932320329/10000000000000:ℚ), (-4660025533/39062500000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(9530553648887/10000000000000:ℚ), (4765571139949/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨12968110136259, 10000000000000, 1⟩ ⟨6484436750951, 5000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10725074600227/10000000000000:ℚ), (-2144704037067/2000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-48074236177/10000000000000:ℚ), (-47932811827/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-48074236177/5000000000000:ℚ), (-47932811827/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(62264986810337/10000000000000:ℚ), (12466491793289/2000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(62168838337983/10000000000000:ℚ), (62236593342791/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(9845018383679/500000000000:ℚ), (197212205154969/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(2188323534037/1000000000000:ℚ), (10970833270819/5000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(10979464607519/5000000000000:ℚ), (5492442547141/2500000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨11235028842313, 10000000000000, 3⟩ ⟨17995544498883, 16000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-43267424097/5000000000000:ℚ), (-86313367/50000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(130524143227/5000000000000:ℚ), (262602701347/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(104914296197/10000000000000:ℚ), (105574688549/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(5442198783/1000000000000:ℚ), (6862199931/1250000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(2989840012931/5000000000000:ℚ), (299051934753/500000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(176999931833/200000000000:ℚ), (8859544876677/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10636985337141/10000000000000:ℚ), (10707811926827/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(1176716049739/1250000000000:ℚ), (379465361187/400000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(4734075192871/5000000000000:ℚ), (9541531629123/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(1345393926891/5000000000000:ℚ), (2703877988979/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(8754232277061/2500000000000:ℚ), (35459992194153/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-2458370792659/10000000000000:ℚ), (-153275014117/625000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨7820496266463, 5000000000000, -1⟩ ⟨7825166940179, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1130633072611/10000000000000:ℚ), (-9002591909/80000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-3582693548837/10000000000000:ℚ), (-3564112070223/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(1387/640:ℚ), (347/160:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(1173496806433/2000000000000:ℚ), (5877338254081/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7820496266463/10000000000000:ℚ) (5867484032165,5869738285620)) (right:=powerIntervalFromScaled (7825166940179/10000000000000:ℚ) (5875086562756,5877338254081)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(3520490419299/2000000000000:ℚ), (17632014762243/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-530367707777/250000000000:ℚ), (-10583282083359/5000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(3647165924177/2500000000000:ℚ), (1459911530021/1000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-7270956666123/5000000000000:ℚ), (-1449852524037/1000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-3154875055699/10000000000000:ℚ), (-3147713425517/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨3647165924177, 2500000000000, -1⟩ ⟨1459911530021, 1000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-11394199906729/10000000000000:ℚ), (-11343650184671/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2836850477169/10000000000000:ℚ), (1422161369307/5000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(2174833059821/10000000000000:ℚ), (2179503733537/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(492158872249/2500000000000:ℚ), (986703096661/5000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-2248538466389/10000000000000:ℚ), (-2233151232829/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(29415600539/500000000000:ℚ), (122234301157/2000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(89419118109/10000000000000:ℚ), (44945399119/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(89419118109/5000000000000:ℚ), (44945399119/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(32723706002829/10000000000000:ℚ), (17087271679419/5000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (7820496266463/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14812719543169/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9054383174277/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (8754232277061/2500000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(17087271679419/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(7820496266463/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14812719543169/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9054383174277/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(8754232277061/2500000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (17087271679419/5000000000000 : ℝ)≤(8754232277061/2500000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell24 (p : ℝ) (ha : (507/160 : ℝ)≤p) (hb : p≤(2029/640 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(507/160:ℚ), (2029/640:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(640/2029:ℚ), (160/507:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(110/15717:ℚ), (450/62899:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(6561366673/312500000000:ℚ), (26828725417/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(976978774583/1250000000000:ℚ), (244390508327/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(185459185431/312500000000:ℚ), (5936220272521/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5934693933792,5936220272521)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5934693933792,5936220272521)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(12673369151/5000000000000:ℚ), (25421523107/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (25346738302,25421523107)) (right:=powerIntervalFromScaled (607/4000:ℚ) (25346738302,25421523107)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(44963364718647/5000000000000:ℚ), (1800483533293/200000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (89926729437294,90024176664650)) (right:=powerIntervalFromScaled (2:ℚ) (89926729437294,90024176664650)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(915646135049/2000000000000:ℚ), (4588663696713/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (976978774583/1250000000000:ℚ) (4578230675245,4579993876028)) (right:=powerIntervalFromScaled (244390508327/312500000000:ℚ) (4586901435690,4588663696713)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(810459185431/312500000000:ℚ), (25936220272521/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(12673369151/2500000000000:ℚ), (25421523107/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(44988711456949/5000000000000:ℚ), (5629688731929/625000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(2915646135049/2000000000000:ℚ), (14588663696713/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(3644557668811/5000000000000:ℚ), (7294331848357/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13506692112633/10000000000000:ℚ), (13508945181457/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (810459185431/312500000000:ℚ) (13506692112633,13508694289669)) (right:=powerIntervalFromScaled (25936220272521/10000000000000:ℚ) (13506942843600,13508945181457)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(9998361552823/5000000000000:ℚ), (20010402098667/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44988711456949/5000000000000:ℚ) (19996723105646,20003557308545)) (right:=powerIntervalFromScaled (5629688731929/625000000000:ℚ) (20003562184346,20010402098667)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9050293546701/10000000000000:ℚ), (4526390623533/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3644557668811/5000000000000:ℚ) (9050293546701,9050738658579)) (right:=powerIntervalFromScaled (7294331848357/10000000000000:ℚ) (9052337041993,9052781247066)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(3700644801841/2500000000000:ℚ), (14815176011861/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(3535384141291/2500000000000:ℚ), (3535988295971/2500000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14141536565164,14143953183884)) (right:=powerIntervalFromScaled (3:ℚ) (14141536565164,14143953183884)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16287514738927/10000000000000:ℚ), (16290298079539/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(2714585789821/5000000000000:ℚ), (5430099359847/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(1004736399977/2500000000000:ℚ), (160812116381/400000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5184823988139/10000000000000:ℚ), (1299355198159/2500000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(473609376467/5000000000000:ℚ), (949706453299/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-976982392311/10000000000000:ℚ), (-122091398459/1250000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-48395929541/156250000000:ℚ), (-619003390187/2000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1194284188791/10000000000000:ℚ), (-238663684871/2000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(37226426307/39062500000:ℚ), (953055364889/1000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨810459185431, 625000000000, 1⟩ ⟨25936220272521, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10724837837681/10000000000000:ℚ), (-10723283558947/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-47932811833/10000000000000:ℚ), (-47791803523/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-47932811833/5000000000000:ℚ), (-47791803523/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(62332458966433/10000000000000:ℚ), (31200002118669/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(62236593342767/10000000000000:ℚ), (15576105157573/2500000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(49303051288723/2500000000000:ℚ), (197524483529473/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(4378843452667/2000000000000:ℚ), (21952671807293/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(10984868446771/5000000000000:ℚ), (10990288912337/5000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨44988711456949, 40000000000000, 3⟩ ⟨5629688731929, 5000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-86360561339/10000000000000:ℚ), (-17065086249/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(261285049/10000000000:ℚ), (52567865547/2000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(525045199/50000000000:ℚ), (26417342851/2500000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(13611334713/2500000000000:ℚ), (6865102351/1250000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(239187883619/400000000000:ℚ), (1495263600023/2500000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(442574699089/500000000000:ℚ), (2215259341847/2500000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(1329615374701/1250000000000:ℚ), (1338471593929/1250000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(4707632994899/5000000000000:ℚ), (4744098723597/5000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(189394226573/200000000000:ℚ), (4771559133001/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(1344119989399/5000000000000:ℚ), (2701318289573/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(1752794434703/500000000000:ℚ), (35499502802087/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-1232169517919/5000000000000:ℚ), (-2458370792657/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨976978774583, 625000000000, -1⟩ ⟨244390508327, 156250000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-226160461403/2000000000000:ℚ), (-562749428703/5000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-3584996688959/10000000000000:ℚ), (-713284900881/2000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(347/160:ℚ), (1389/640:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(5857638357087/10000000000000:ℚ), (586748403217/1000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (976978774583/1250000000000:ℚ) (5857638357087,5859894292461)) (right:=powerIntervalFromScaled (244390508327/312500000000:ℚ) (5865230644454,5867484032170)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(17572915071261/10000000000000:ℚ), (1760245209651/1000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-21187448785469/10000000000000:ℚ), (-10569669787833/5000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(3644557668811/2500000000000:ℚ), (7294331848357/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-1816702696769/1250000000000:ℚ), (-927376051/640000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-3162029072013/10000000000000:ℚ), (-3154875055693/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨3644557668811, 2500000000000, -1⟩ ⟨7294331848357, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-11378746518459/10000000000000:ℚ), (-5664110862431/5000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(1420828129401/5000000000000:ℚ), (2849119359897/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(68109491673/312500000000:ℚ), (273021225417/1250000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1972514857463/10000000000000:ℚ), (395456228721/2000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-1124949046441/5000000000000:ℚ), (-558627141523/2500000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(3698488537/62500000000:ℚ), (122922158761/2000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(8972233659/1000000000000:ℚ), (11274279343/1250000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(8972233659/500000000000:ℚ), (11274279343/625000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(16402327920393/5000000000000:ℚ), (17125356326083/5000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (976978774583/1250000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14815176011861/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(4526390623533/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (1752794434703/500000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(17125356326083/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(976978774583/1250000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14815176011861/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (4526390623533/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(1752794434703/500000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (17125356326083/5000000000000 : ℝ)≤(1752794434703/500000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell25 (p : ℝ) (ha : (2029/640 : ℝ)≤p) (hb : p≤(203/64 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(2029/640:ℚ), (203/64:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(64/203:ℚ), (640/2029:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(450/62899:ℚ), (46/6293:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(42925960667/2000000000000:ℚ), (219291276021/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(7811168723979/10000000000000:ℚ), (1563166039333/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(5933167987523/10000000000000:ℚ), (1186938786759/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5933167987523,5934693933795)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5933167987523,5934693933795)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(12636086751/5000000000000:ℚ), (5069347661/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (25272173502,25346738305)) (right:=powerIntervalFromScaled (607/4000:ℚ) (25272173502,25346738305)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(90024176664647/10000000000000:ℚ), (90121729488661/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (90024176664647,90121729488661)) (right:=powerIntervalFromScaled (2:ℚ) (90024176664647,90121729488661)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(285488513661/625000000000:ℚ), (18312922701/40000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7811168723979/10000000000000:ℚ) (4567816218576,4569579668116)) (right:=powerIntervalFromScaled (1563166039333/2000000000000:ℚ) (4576468153262,4578230675250)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(25933167987523/10000000000000:ℚ), (5186938786759/2000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(12636086751/2500000000000:ℚ), (5069347661/1000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(90074721011651/10000000000000:ℚ), (90172422965271/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(910488513661/625000000000:ℚ), (58312922701/40000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(910488513661/1250000000000:ℚ), (58312922701/80000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(1688055211061/1250000000000:ℚ), (3376673028159/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25933167987523/10000000000000:ℚ) (13504441688488,13506441436040)) (right:=powerIntervalFromScaled (5186938786759/2000000000000:ℚ) (13504692204501,13506692112636)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(2499588804663/1250000000000:ℚ), (250129783059/125000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (90074721011651/10000000000000:ℚ) (19996710437304,20003541260794)) (right:=powerIntervalFromScaled (90172422965271/10000000000000:ℚ) (20003546115465,20010382644720)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(4524349353223/5000000000000:ℚ), (9051183353779/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (910488513661/1250000000000:ℚ) (9048698706446,9049144306257)) (right:=powerIntervalFromScaled (58312922701/80000000000:ℚ) (9050738658577,9051183353779)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14805039065483/10000000000000:ℚ), (14817630455451/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(14139122739643/10000000000000:ℚ), (14141536565167/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14139122739643,14141536565167)) (right:=powerIntervalFromScaled (3:ℚ) (14139122739643,14141536565167)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16284734615383/10000000000000:ℚ), (4071878684733/2500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(2714122435897/5000000000000:ℚ), (1357292894911/2500000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(4018929895289/10000000000000:ℚ), (4020285847339/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5182369544549/10000000000000:ℚ), (5194960934517/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(948816646221/10000000000000:ℚ), (475650646777/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-488365593837/5000000000000:ℚ), (-7811840381/80000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-48407331811/156250000000:ℚ), (-1547873450493/5000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1194635856829/10000000000000:ℚ), (-298417527973/2500000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(4764688368497/5000000000000:ℚ), (4764982567297/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨25933167987523, 20000000000000, 1⟩ ⟨5186938786759, 4000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10724600991423/10000000000000:ℚ), (-5361523424443/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-4779180353/1000000000000:ℚ), (-23825605019/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-4779180353/500000000000:ℚ), (-23825605019/2500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(31200002118663/5000000000000:ℚ), (62467622702257/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(31152210315133/5000000000000:ℚ), (62372320282181/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(19752448352939/1000000000000:ℚ), (197837203395043/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(1095259931107/500000000000:ℚ), (4392735301827/2000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(10990272331729/5000000000000:ℚ), (21991385552367/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨90074721011651, 80000000000000, 3⟩ ⟨90172422965271, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-86186930227/10000000000000:ℚ), (-16868154323/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(130760947629/5000000000000:ℚ), (65769009449/2500000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(13137977039/1250000000000:ℚ), (105764087153/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(54468681667/10000000000000:ℚ), (6868003763/1250000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(5979714152661/10000000000000:ℚ), (5981070104711/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(553311885191/625000000000:ℚ), (1107816081747/1250000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10636859918659/10000000000000:ℚ), (107077328371/100000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9416801622569/10000000000000:ℚ), (1186219863599/1250000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(2367817576059/2500000000000:ℚ), (596543933681/625000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(1342847704813/5000000000000:ℚ), (674690477779/2500000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(8773717927121/2500000000000:ℚ), (4442379664819/1250000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-1235152478913/5000000000000:ℚ), (-492867807167/2000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨7811168723979, 5000000000000, -1⟩ ⟨1563166039333, 1000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-226192518703/2000000000000:ℚ), (-225132956319/2000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-1793635988153/5000000000000:ℚ), (-35687091279/100000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(1389/640:ℚ), (139/64:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(5847801244587/10000000000000:ℚ), (5857638357091/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7811168723979/10000000000000:ℚ) (5847801244587,5850058844700)) (right:=powerIntervalFromScaled (1563166039333/2000000000000:ℚ) (5855383290204,5857638357091)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(17543403733761/10000000000000:ℚ), (17572915071273/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-21160187047579/10000000000000:ℚ), (-21112112861661/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(910488513661/625000000000:ℚ), (58312922701/40000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-3631324477549/2500000000000:ℚ), (-7240972286679/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-3169175466273/10000000000000:ℚ), (-395253634001/1250000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨910488513661, 625000000000, -1⟩ ⟨58312922701, 40000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-2840817209547/2500000000000:ℚ), (-2262553821417/2000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2846449938663/10000000000000:ℚ), (1426951940331/5000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(436833960667/2000000000000:ℚ), (2188831276021/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1976389447409/10000000000000:ℚ), (123821957561/625000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-2251235506939/10000000000000:ℚ), (-2235843748421/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(148803607931/2500000000000:ℚ), (618060132241/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(45012651407/5000000000000:ℚ), (11312176889/1250000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(45012651407/2500000000000:ℚ), (11312176889/625000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(32885714524959/10000000000000:ℚ), (4290877904057/1250000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (7811168723979/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14817630455451/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9051183353779/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (8773717927121/2500000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(4290877904057/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(7811168723979/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14817630455451/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9051183353779/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(8773717927121/2500000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (4290877904057/1250000000000 : ℝ)≤(8773717927121/2500000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell26 (p : ℝ) (ha : (203/64 : ℝ)≤p) (hb : p≤(2031/640 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(203/64:ℚ), (2031/640:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(640/2031:ℚ), (64/203:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(46/6293:ℚ), (470/62961:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(10964563801/500000000000:ℚ), (13996759899/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(487906990101/625000000000:ℚ), (390558436199/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(5931642433609/10000000000000:ℚ), (2966583993763/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5931642433609,5933167987526)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5931642433609,5933167987526)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(3149728507/1250000000000:ℚ), (5054434701/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (25197828056,25272173505)) (right:=powerIntervalFromScaled (607/4000:ℚ) (25197828056,25272173505)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(45060864744329/5000000000000:ℚ), (45109694011879/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (90121729488658,90219388023758)) (right:=powerIntervalFromScaled (2:ℚ) (90121729488658,90219388023758)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(4557420309417/10000000000000:ℚ), (4567816218581/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (487906990101/625000000000:ℚ) (4557420309417,4559183993821)) (right:=powerIntervalFromScaled (390558436199/500000000000:ℚ) (4566053449574,4567816218581)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(25931642433609/10000000000000:ℚ), (12966583993763/5000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(3149728507/625000000000:ℚ), (5054434701/1000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(9017212514477/1000000000000:ℚ), (5641870773173/625000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(14557420309417/10000000000000:ℚ), (14567816218581/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(1819677538677/2500000000000:ℚ), (7283908109291/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(2700438780893/2000000000000:ℚ), (3376110422123/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25931642433609/10000000000000:ℚ) (13502193904465,13504191226803)) (right:=powerIntervalFromScaled (12966583993763/5000000000000:ℚ) (13502444205808,13504441688492)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(624896807463/312500000000:ℚ), (20010363267503/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9017212514477/1000000000000:ℚ) (19996697838816,20003525286284)) (right:=powerIntervalFromScaled (5641870773173/625000000000:ℚ) (20003530119918,20010363267503)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(226177697361/250000000000:ℚ), (9049589489179/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1819677538677/2500000000000:ℚ) (9047107894440,9047553979781)) (right:=powerIntervalFromScaled (7283908109291/10000000000000:ℚ) (9049144306255,9049589489179)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(7403748448133/5000000000000:ℚ), (592803315049/400000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(883544481407/625000000000:ℚ), (7069561369823/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14136711702512,14139122739646)) (right:=powerIntervalFromScaled (3:ℚ) (14136711702512,14139122739646)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(2035244712921/1250000000000:ℚ), (4071183653847/2500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(678414904307/1250000000000:ℚ), (1357061217949/2500000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(1004728547771/2500000000000:ℚ), (4020268787579/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(207196684951/400000000000:ℚ), (2596251551867/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(950410510821/10000000000000:ℚ), (23822302639/250000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-976480047627/10000000000000:ℚ), (-122028621519/1250000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-1549399200571/5000000000000:ℚ), (-774119067761/2500000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-298746831123/2500000000000:ℚ), (-1194021599109/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(2382197114019/2500000000000:ℚ), (2382344184249/2500000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨25931642433609, 20000000000000, 1⟩ ⟨12966583993763, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-670272753843/625000000000:ℚ), (-2144562011037/2000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-9530242009/2000000000000:ℚ), (-950220603/200000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-9530242009/1000000000000:ℚ), (-950220603/100000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(12493524540449/2000000000000:ℚ), (62535314440517/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(12474464056431/2000000000000:ℚ), (62440292380217/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(2472965042437/125000000000:ℚ), (39630073070069/2000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(21916179418677/10000000000000:ℚ), (21974680649061/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(21991352524419/10000000000000:ℚ), (11001096685637/5000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨9017212514477, 8000000000000, 3⟩ ⟨5641870773173, 5000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-86013952597/10000000000000:ℚ), (-8335937679/5000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(261758825193/10000000000000:ℚ), (263312831497/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(2629965643/250000000000:ℚ), (13232354473/1250000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(13623004069/2500000000000:ℚ), (54967233337/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(5979731212421/10000000000000:ℚ), (1495271452229/2500000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(4427242568421/5000000000000:ℚ), (1772803747559/2000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(2659199025647/2500000000000:ℚ), (1070769218613/1000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(4709167649699/5000000000000:ℚ), (237282960441/250000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(4736413657837/5000000000000:ℚ), (9546285650977/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(2683154140917/10000000000000:ℚ), (2696208848229/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(1405355126239/400000000000:ℚ), (35578595748191/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-30953357013/125000000000:ℚ), (-2470304957823/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨487906990101, 312500000000, -1⟩ ⟨390558436199, 250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1131113969469/10000000000000:ℚ), (-1125821798523/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-3589519487487/10000000000000:ℚ), (-357096601719/1000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(139/64:ℚ), (1391/640:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(1459493177581/2500000000000:ℚ), (5847801244591/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (487906990101/625000000000:ℚ) (5837972710324,5840231958038)) (right:=powerIntervalFromScaled (390558436199/500000000000:ℚ) (5845544515710,5847801244591)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(4378479532743/2500000000000:ℚ), (17543403733773/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-1056646161063/500000000000:ℚ), (-10542442074081/5000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(1819677538677/1250000000000:ℚ), (7283908109291/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-725847120303/500000000000:ℚ), (-7236803317599/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-1588157115171/5000000000000:ℚ), (-792293866567/2500000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨1819677538677, 1250000000000, -1⟩ ⟨7283908109291, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-709235433737/625000000000:ℚ), (-1412161550607/1250000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2851231532463/10000000000000:ℚ), (71466907917/250000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(109441563801/500000000000:ℚ), (137093009899/625000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1980259271687/10000000000000:ℚ), (496254184569/2500000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-450510146351/2000000000000:ℚ), (-2237156802967/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(149670200177/2500000000000:ℚ), (621519513713/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(90328013907/10000000000000:ℚ), (22700084121/2500000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(90328013907/5000000000000:ℚ), (22700084121/1250000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(32966882276559/10000000000000:ℚ), (34403475003497/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (487906990101/625000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(592803315049/400000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9049589489179/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (1405355126239/400000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(34403475003497/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(487906990101/625000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (592803315049/400000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9049589489179/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(1405355126239/400000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (34403475003497/10000000000000 : ℝ)≤(1405355126239/400000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell27 (p : ℝ) (ha : (2031/640 : ℝ)≤p) (hb : p≤(127/40 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(2031/640:ℚ), (127/40:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(40/127:ℚ), (640/2031:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(470/62961:ℚ), (30/3937:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(223948158383/10000000000000:ℚ), (228600457201/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(7801859542799/10000000000000:ℚ), (7806511841617/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(5930117271951/10000000000000:ℚ), (1482910608403/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5930117271951,5931642433612)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5930117271951,5931642433612)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(12561850659/5000000000000:ℚ), (25197828059/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (25123701318,25197828059)) (right:=powerIntervalFromScaled (607/4000:ℚ) (25123701318,25197828059)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(18043877604751/2000000000000:ℚ), (22579288096123/2500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (90219388023755,90317152384492)) (right:=powerIntervalFromScaled (2:ℚ) (90219388023755,90317152384492)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(568380366307/1250000000000:ℚ), (2278710154711/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7801859542799/10000000000000:ℚ) (4547042930456,4548806835889)) (right:=powerIntervalFromScaled (7806511841617/10000000000000:ℚ) (4555657307285,4557420309422)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(25930117271951/10000000000000:ℚ), (6482910608403/2500000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(12561850659/2500000000000:ℚ), (25197828059/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(90269635426391/10000000000000:ℚ), (9036754804061/1000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(1818380366307/1250000000000:ℚ), (7278710154711/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(1818380366307/2500000000000:ℚ), (7278710154711/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(674997437801/500000000000:ℚ), (13502193904469/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25930117271951/10000000000000:ℚ) (13499948756020,13501943657403)) (right:=powerIntervalFromScaled (6482910608403/2500000000000:ℚ) (13500198842975,13502193904469)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(19996685309847/10000000000000:ℚ), (20010343966671/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (90269635426391/10000000000000:ℚ) (19996685309847,20003509384676)) (right:=powerIntervalFromScaled (9036754804061/1000000000000:ℚ) (20003514197365,20010343966671)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9045521105433/10000000000000:ℚ), (9047999648023/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1818380366307/2500000000000:ℚ) (9045521105433,9045967673908)) (right:=powerIntervalFromScaled (7278710154711/10000000000000:ℚ) (9047553979779,9047999648023)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14809952702003/10000000000000:ℚ), (3705633319117/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(14134303448979/10000000000000:ℚ), (2827342340503/2000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14134303448979,14136711702515)) (right:=powerIntervalFromScaled (3:ℚ) (14134303448979,14136711702515)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16279183997361/10000000000000:ℚ), (4070489425843/2500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5426394665787/10000000000000:ℚ), (2713659617229/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(4018898487297/10000000000000:ℚ), (4020251730243/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(1294366680883/2500000000000:ℚ), (5190047297997/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(952000351977/10000000000000:ℚ), (954478894567/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-488114486077/5000000000000:ℚ), (-975977961237/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-3099526986589/10000000000000:ℚ), (-3097205061363/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-149417323979/1250000000000:ℚ), (-149296610757/1250000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(4764100145911/5000000000000:ℚ), (4764394228039/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨25930117271951, 20000000000000, 1⟩ ⟨6482910608403, 5000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-1072412704791/1000000000000:ℚ), (-5361286588939/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-11877757539/2500000000000:ℚ), (-592140783/125000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-11877757539/1250000000000:ℚ), (-592140783/62500000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(12507062888101/2000000000000:ℚ), (62603079531519/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(62440292380193/10000000000000:ℚ), (62508337006239/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(49537591337567/2500000000000:ℚ), (198463969994809/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(21927159654837/10000000000000:ℚ), (10992842114481/5000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(1100108023803/500000000000:ℚ), (22013001281031/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨90269635426391, 80000000000000, 3⟩ ⟨9036754804061, 8000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-42920813097/5000000000000:ℚ), (-8238123549/5000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(261995838771/10000000000000:ℚ), (65887427201/2500000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(105293468011/10000000000000:ℚ), (105953617283/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(54515342683/10000000000000:ℚ), (5499042851/1000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(5979748269757/10000000000000:ℚ), (5981101512703/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(4427989452249/5000000000000:ℚ), (4432753810099/5000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(2659182887921/2500000000000:ℚ), (2676912700203/2500000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(2354966755863/2500000000000:ℚ), (4746437988451/5000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(1894876473227/2000000000000:ℚ), (2386966601353/2500000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(83769255229/312500000000:ℚ), (538731819109/2000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(17586454020489/5000000000000:ℚ), (35618178095707/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-2482229847891/10000000000000:ℚ), (-1238134280519/5000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨7801859542799, 5000000000000, -1⟩ ⟨7806511841617, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-70703529509/625000000000:ℚ), (-1125969945437/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-1795869649529/5000000000000:ℚ), (-1786597624361/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(1391/640:ℚ), (87/40:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(5828152769879/10000000000000:ℚ), (729746588791/1250000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7801859542799/10000000000000:ℚ) (5828152769879,5830413648099)) (right:=powerIntervalFromScaled (7806511841617/10000000000000:ℚ) (5835714336586,5837972710328)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(17484458309637/10000000000000:ℚ), (2189239766373/1250000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-10552828715021/5000000000000:ℚ), (-21057653558359/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(1818380366307/1250000000000:ℚ), (7278710154711/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-1813569390953/1250000000000:ℚ), (-14465237048029/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-1591722678059/5000000000000:ℚ), (-3176314230337/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨1818380366307, 1250000000000, -1⟩ ⟨7278710154711, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-11332240897287/10000000000000:ℚ), (-11281791691911/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2856001055931/10000000000000:ℚ), (2863436683701/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(2193488158383/10000000000000:ℚ), (2198140457201/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1984124343117/10000000000000:ℚ), (994438704153/5000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-225384379061/1000000000000:ℚ), (-2238447752989/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(602157265321/10000000000000:ℚ), (78123616339/1250000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(11328808377/1250000000000:ℚ), (45551498009/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(11328808377/625000000000:ℚ), (45551498009/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(4131019914551/1250000000000:ℚ), (4310008483417/1250000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (7801859542799/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(3705633319117/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9047999648023/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (17586454020489/5000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(4310008483417/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(7801859542799/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (3705633319117/2500000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9047999648023/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(17586454020489/5000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (4310008483417/1250000000000 : ℝ)≤(17586454020489/5000000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell28 (p : ℝ) (ha : (127/40 : ℝ)≤p) (hb : p≤(2033/640 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(127/40:ℚ), (2033/640:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(640/2033:ℚ), (40/127:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(30/3937:ℚ), (490/63023:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(571501143/25000000000:ℚ), (233248179237/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(7797211820763/10000000000000:ℚ), (19504648857/25000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(5928592502447/10000000000000:ℚ), (2965058635977/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5928592502447,5930117271954)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5928592502447,5930117271954)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(12524896323/5000000000000:ℚ), (25123701321/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (25049792646,25123701321)) (right:=powerIntervalFromScaled (607/4000:ℚ) (25049792646,25123701321)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(90317152384489/10000000000000:ℚ), (4520751134277/500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (90317152384489,90415022685540)) (right:=powerIntervalFromScaled (2:ℚ) (90317152384489,90415022685540)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(2268342032171/5000000000000:ℚ), (4547042930461/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7797211820763/10000000000000:ℚ) (4536684064342,4538448177025)) (right:=powerIntervalFromScaled (19504648857/25000000000:ℚ) (4545279709024,4547042930461)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(25928592502447/10000000000000:ℚ), (12965058635977/5000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(12524896323/2500000000000:ℚ), (25123701321/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(90367251969781/10000000000000:ℚ), (45232635044091/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(7268342032171/5000000000000:ℚ), (14547042930461/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7268342032171/10000000000000:ℚ), (7273521465231/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(6748853119309/5000000000000:ℚ), (13499948756023/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25928592502447/10000000000000:ℚ) (13497706238618,13499698723298)) (right:=powerIntervalFromScaled (12965058635977/5000000000000:ℚ) (13497956111470,13499948756023)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(3999334570013/2000000000000:ℚ), (10005162370941/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (90367251969781/10000000000000:ℚ) (19996672850065,20003493555634)) (right:=powerIntervalFromScaled (45232635044091/5000000000000:ℚ) (20003498347467,20010324741882)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(282623072943/312500000000:ℚ), (361856553003/400000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7268342032171/10000000000000:ℚ) (9043938334176,9044385383393)) (right:=powerIntervalFromScaled (7273521465231/10000000000000:ℚ) (9045967673906,9046413825075)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(7406203242491/5000000000000:ℚ), (14824981658463/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(14131897974259/10000000000000:ℚ), (7067151724491/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14131897974259,14134303448982)) (right:=powerIntervalFromScaled (3:ℚ) (14131897974259,14134303448982)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(4069103372963/2500000000000:ℚ), (8139591998683/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(108509423279/200000000000:ℚ), (5426394665789/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(502360347991/1250000000000:ℚ), (4020234675329/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5175018341537/10000000000000:ℚ), (2593796757509/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(38143446997/400000000000:ℚ), (29876927057/312500000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-975977961239/10000000000000:ℚ), (-487863507431/5000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-3100254992499/10000000000000:ℚ), (-1548966636093/5000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-11956896589/100000000000:ℚ), (-597361986391/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(9527612244217/10000000000000:ℚ), (595512518239/625000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨25928592502447, 20000000000000, 1⟩ ⟨12965058635977, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-2680972487681/2500000000000:ℚ), (-10722336216999/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-23685631323/5000000000000:ℚ), (-23615953149/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-23685631323/2500000000000:ℚ), (-23615953149/2500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(62603079531507/10000000000000:ℚ), (62670918054751/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(12501667401243/2000000000000:ℚ), (12515290848431/2000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(49615992498683/2500000000000:ℚ), (49694504482149/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(4387627866501/2000000000000:ℚ), (21996687250717/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(22012968518017/10000000000000:ℚ), (2202380928127/1000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨90367251969781, 80000000000000, 3⟩ ⟨45232635044091, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-17133989753/2000000000000:ℚ), (-162812673/100000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(262232935957/10000000000000:ℚ), (263786669683/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(105388343169/10000000000000:ℚ), (21209686327/2000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(6817332611/1250000000000:ℚ), (55013615623/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(5979765324671/10000000000000:ℚ), (747639652009/1250000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(4428735733691/5000000000000:ℚ), (8866995302539/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(5318333134117/5000000000000:ℚ), (334612771357/312500000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(4710698398947/5000000000000:ℚ), (1898886317947/2000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(4737967729391/5000000000000:ℚ), (4774722602679/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(669520370881/2500000000000:ℚ), (1345556323853/5000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(8802990341987/2500000000000:ℚ), (7131556873163/2000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-2488188820787/10000000000000:ℚ), (-155139365493/625000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨7797211820763, 5000000000000, -1⟩ ⟨19504648857, 12500000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-565695069361/5000000000000:ℚ), (-563054629747/5000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-718786297507/2000000000000:ℚ), (-3575396898893/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(87/40:ℚ), (1393/640:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(2909170719373/5000000000000:ℚ), (5828152769883/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7797211820763/10000000000000:ℚ) (5818341438746,5820603930420)) (right:=powerIntervalFromScaled (19504648857/25000000000:ℚ) (5825892768371,5828152769883)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(8727512158119/5000000000000:ℚ), (17484458309649/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-329349840581/156250000000:ℚ), (-21030421215131/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7268342032171/5000000000000:ℚ), (7273521465231/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-14500136141013/10000000000000:ℚ), (-14456835877683/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-3190568835549/10000000000000:ℚ), (-3183445356113/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7268342032171, 5000000000000, -1⟩ ⟨7273521465231, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-113166907849/100000000000:ℚ), (-5633133521067/5000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(114430340991/400000000000:ℚ), (89630781171/312500000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(5495351143/25000000000:ℚ), (2202788179237/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1987984674477/10000000000000:ℚ), (1992733343837/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-2255114706897/10000000000000:ℚ), (-279964577729/1250000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(302821908939/5000000000000:ℚ), (15711709391/250000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(909326593/100000000000:ℚ), (45702695443/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(909326593/50000000000:ℚ), (45702695443/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(1656477293099/500000000000:ℚ), (34556801729871/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (7797211820763/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14824981658463/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(361856553003/400000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (8802990341987/2500000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(34556801729871/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(7797211820763/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14824981658463/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (361856553003/400000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(8802990341987/2500000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (34556801729871/10000000000000 : ℝ)≤(8802990341987/2500000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell29 (p : ℝ) (ha : (2033/640 : ℝ)≤p) (hb : p≤(1017/320 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(2033/640:ℚ), (1017/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(320/1017:ℚ), (640/2033:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(490/63023:ℚ), (250/31527:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(58312044809/2500000000000:ℚ), (5947283281/250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(194814216719/250000000000:ℚ), (1949302955191/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(1481767031249/2500000000000:ℚ), (118571850049/200000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5927068124996,5928592502450)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5927068124996,5928592502450)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(24976101397/10000000000000:ℚ), (25049792649/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (24976101397,25049792649)) (right:=powerIntervalFromScaled (607/4000:ℚ) (24976101397,25049792649)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(90415022685537/10000000000000:ℚ), (905129990417/100000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (90415022685537,90512999041700)) (right:=powerIntervalFromScaled (2:ℚ) (90415022685537,90512999041700)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(2263171846847/5000000000000:ℚ), (4536684064347/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (194814216719/250000000000:ℚ) (4526343693694,4528107999908)) (right:=powerIntervalFromScaled (1949302955191/2500000000000:ℚ) (4534920637381,4536684064347)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(6481767031249/2500000000000:ℚ), (518571850049/200000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(24976101397/5000000000000:ℚ), (25049792649/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(90464974888331/10000000000000:ℚ), (45281549313499/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(7263171846847/5000000000000:ℚ), (14536684064347/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7263171846847/10000000000000:ℚ), (3634171016087/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(1686933293467/1250000000000:ℚ), (13497706238621/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6481767031249/2500000000000:ℚ) (13495466347736,13497456419953)) (right:=powerIntervalFromScaled (518571850049/200000000000:ℚ) (13495716006767,13497706238621)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(19996660459141/10000000000000:ℚ), (10005152796397/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (90464974888331/10000000000000:ℚ) (19996660459141,20003477798821)) (right:=powerIntervalFromScaled (45281549313499/5000000000000:ℚ) (20003482569890,20010305592794)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(4521179787709/5000000000000:ℚ), (9044832015099/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7263171846847/10000000000000:ℚ) (9042359575418,9042807102996)) (right:=powerIntervalFromScaled (3634171016087/5000000000000:ℚ) (9044385383392,9044832015099)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(231482160117/156250000000:ℚ), (14827428024487/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(7064747636791/5000000000000:ℚ), (7065948987131/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14129495273582,14131897974262)) (right:=powerIntervalFromScaled (3:ℚ) (14129495273582,14131897974262)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(4068411545337/2500000000000:ℚ), (16276413491857/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(1356137181779/2500000000000:ℚ), (5425471163953/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(2009433540491/5000000000000:ℚ), (2010108811417/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5172571975513/10000000000000:ℚ), (81017839883/156250000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(955167984901/10000000000000:ℚ), (478820212291/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-60982938429/625000000000:ℚ), (-975476133011/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-620196483823/2000000000000:ℚ), (-3098660903767/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-598020262871/5000000000000:ℚ), (-149384357417/1250000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(2381756078311/2500000000000:ℚ), (9527612244219/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨6481767031249, 5000000000000, 1⟩ ⟨518571850049, 400000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10723652769961/10000000000000:ℚ), (-536104958629/500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-92249817/19531250000:ℚ), (-47092959911/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-92249817/9765625000:ℚ), (-47092959911/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(62670918054739/10000000000000:ℚ), (12547766017957/2000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(62576454242131/10000000000000:ℚ), (62644644169963/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(198778017928519/10000000000000:ℚ), (24886563719083/1250000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(21949118453557/10000000000000:ℚ), (4401537943241/2000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(11011888324963/5000000000000:ℚ), (2203461737163/1000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨90464974888331, 80000000000000, 3⟩ ⟨45281549313499, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-85498918073/10000000000000:ℚ), (-16086933721/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(3280876459/125000000000:ℚ), (132011857051/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(52741625591/5000000000000:ℚ), (26535819707/2500000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(10912394179/2000000000000:ℚ), (1375919867/250000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(2989891188583/5000000000000:ℚ), (2990566459509/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(4429481413427/5000000000000:ℚ), (8868481786163/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10636600254507/10000000000000:ℚ), (133844572953/125000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(4711462312939/5000000000000:ℚ), (2373996314821/2500000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9477486596773/10000000000000:ℚ), (2387755513491/2500000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(1337775042093/5000000000000:ℚ), (537713899873/2000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(35251038141329/10000000000000:ℚ), (4462176820393/1250000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-623536370533/2500000000000:ℚ), (-497637764157/2000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨194814216719, 125000000000, -1⟩ ⟨1949302955191, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-141439375787/1250000000000:ℚ), (-140779972221/1250000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-719219225877/2000000000000:ℚ), (-1788785522033/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(1393/640:ℚ), (697/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(726067341543/1250000000000:ℚ), (4654673151/8000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (194814216719/250000000000:ℚ) (5808538732344,5810802820462)) (right:=powerIntervalFromScaled (1949302955191/2500000000000:ℚ) (5816079826516,5818341438750)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(2178202024629/1250000000000:ℚ), (13964019453/8000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-4210224089127/2000000000000:ℚ), (-10501593620549/5000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7263171846847/5000000000000:ℚ), (3634171016087/2500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-14491685512559/10000000000000:ℚ), (-14448403190249/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-5116295457/16000000000:ℚ), (-398821104443/1250000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7263171846847, 5000000000000, -1⟩ ⟨3634171016087, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-2260223335403/2000000000000:ℚ), (-1406339816203/1250000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2865503954703/10000000000000:ℚ), (1436460636873/5000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(550697044809/2500000000000:ℚ), (55185783281/250000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1991840278513/10000000000000:ℚ), (998292278797/5000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-225636350409/1000000000000:ℚ), (-2240963432951/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(609140450613/10000000000000:ℚ), (126391568159/2000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(91234587937/10000000000000:ℚ), (2292687957/250000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(91234587937/5000000000000:ℚ), (2292687957/125000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(8302760532037/2500000000000:ℚ), (17316838248653/5000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (194814216719/250000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14827428024487/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9044832015099/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (35251038141329/10000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(17316838248653/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(194814216719/250000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14827428024487/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9044832015099/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(35251038141329/10000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (17316838248653/5000000000000 : ℝ)≤(35251038141329/10000000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell30 (p : ℝ) (ha : (1017/320 : ℝ)≤p) (hb : p≤(407/128 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(1017/320:ℚ), (407/128:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(128/407:ℚ), (320/1017:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(250/31527:ℚ), (102/12617:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(237891331239/10000000000000:ℚ), (4850598399/200000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(155758601601/200000000000:ℚ), (7792568668761/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(2962772069749/5000000000000:ℚ), (5927068124999/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5925544139498,5927068124999)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5925544139498,5927068124999)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(24902626933/10000000000000:ℚ), (124880507/50000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (24902626933,24976101400)) (right:=powerIntervalFromScaled (607/4000:ℚ) (24902626933,24976101400)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(90512999041697/10000000000000:ℚ), (90611081567899/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (90512999041697,90611081567899)) (right:=powerIntervalFromScaled (2:ℚ) (90512999041697,90611081567899)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(35281420321/78125000000:ℚ), (4526343693699/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (155758601601/200000000000:ℚ) (4516021801088,4517786287171)) (right:=powerIntervalFromScaled (7792568668761/10000000000000:ℚ) (4524580074919,4526343693699)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(12962772069749/5000000000000:ℚ), (25927068124999/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(24902626933/5000000000000:ℚ), (124880507/25000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(90562804295563/10000000000000:ℚ), (90661033770699/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(113406420321/78125000000:ℚ), (14526343693699/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(113406420321/156250000000:ℚ), (145263436937/200000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13493229078861/10000000000000:ℚ), (13495466347739/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12962772069749/5000000000000:ℚ) (13493229078861,13495216742845)) (right:=powerIntervalFromScaled (25927068124999/10000000000000:ℚ) (13493478524352,13495466347739)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(3999329627349/2000000000000:ℚ), (20010286519067/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (90562804295563/10000000000000:ℚ) (19996648136745,20003462113904)) (right:=powerIntervalFromScaled (90661033770699/10000000000000:ℚ) (20003466864299,20010286519067)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9040784823911/10000000000000:ℚ), (4521627106429/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (113406420321/156250000000:ℚ) (9040784823911,9041232827474)) (right:=powerIntervalFromScaled (145263436937/200000000000:ℚ) (9042807102994,9043254212858)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(7408653995901/5000000000000:ℚ), (7414936188409/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(7063547671093/5000000000000:ℚ), (2825899054717/2000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14127095342186,14129495273585)) (right:=powerIntervalFromScaled (3:ℚ) (14127095342186,14129495273585)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(8135441030181/5000000000000:ℚ), (2034205772669/1250000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(2711813676727/5000000000000:ℚ), (2712274363559/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(4018851378457/10000000000000:ℚ), (2010100286379/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(2585063811591/5000000000000:ℚ), (2591346004099/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(478372893571/5000000000000:ℚ), (959215176089/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-975476133013/10000000000000:ℚ), (-243806328917/2500000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-310170926669/1000000000000:ℚ), (-3099387956357/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1196391192409/10000000000000:ℚ), (-1195425545771/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(4763218249443/5000000000000:ℚ), (4763512156623/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨12962772069749, 10000000000000, 1⟩ ⟨25927068124999, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-2144683101131/2000000000000:ℚ), (-10721862044657/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-23546479959/5000000000000:ℚ), (-23477211139/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-23546479959/2500000000000:ℚ), (-23477211139/2500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(62738830089773/10000000000000:ℚ), (31403407858141/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(62644644169937/10000000000000:ℚ), (31356453435863/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(199092509752581/10000000000000:ℚ), (49851861517173/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(4392019403973/2000000000000:ℚ), (11009345813647/5000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(11017292435713/5000000000000:ℚ), (5511356387937/2500000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨90562804295563, 80000000000000, 3⟩ ⟨90661033770699, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-85328531883/10000000000000:ℚ), (-3973311033/2500000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(131353690513/5000000000000:ℚ), (10570433681/400000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(26394548009/2500000000000:ℚ), (106238158847/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(10917054541/2000000000000:ℚ), (55059965683/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(2989899713621/5000000000000:ℚ), (5981148621543/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(1107556623033/1250000000000:ℚ), (8869967072427/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(5318266756387/5000000000000:ℚ), (10707522261523/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(2356112627637/2500000000000:ℚ), (9497536988699/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9479035783253/10000000000000:ℚ), (4776298477191/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(1336510981999/5000000000000:ℚ), (20984606603/78125000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(8822534591389/2500000000000:ℚ), (35737068692449/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-312512479291/1250000000000:ℚ), (-2494145482129/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨155758601601, 100000000000, -1⟩ ⟨7792568668761, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1131631111873/10000000000000:ℚ), (-1126361537237/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-1799116650517/5000000000000:ℚ), (-3579717760531/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(697/320:ℚ), (279/128:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(2899372333001/5000000000000:ℚ), (5808538732349/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (155758601601/200000000000:ℚ) (5798744666002,5801010333597)) (right:=powerIntervalFromScaled (7792568668761/10000000000000:ℚ) (5806275526397,5808538732349)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(8698116999003/5000000000000:ℚ), (17425616197047/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-21023849498081/10000000000000:ℚ), (-20975951758537/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(113406420321/78125000000:ℚ), (145263436937/100000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-14483203308847/10000000000000:ℚ), (-2887987810399/2000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-3204792823383/10000000000000:ℚ), (-159884233031/500000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨113406420321, 78125000000, -1⟩ ⟨145263436937, 100000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-11285518648227/10000000000000:ℚ), (-2808786557153/2500000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(1435118680713/5000000000000:ℚ), (2877645528267/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(2207431331239/10000000000000:ℚ), (44241398399/200000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1995691167929/10000000000000:ℚ), (2000431062273/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-1128795102889/5000000000000:ℚ), (-2242188209883/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(9572611807/156250000000:ℚ), (39716082399/625000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(91536250121/10000000000000:ℚ), (23002343851/2500000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(91536250121/5000000000000:ℚ), (23002343851/1250000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(33292648328387/10000000000000:ℚ), (8677673019487/2500000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (155758601601/200000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(7414936188409/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(4521627106429/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (8822534591389/2500000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(8677673019487/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(155758601601/200000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (7414936188409/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (4521627106429/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(8822534591389/2500000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (8677673019487/2500000000000 : ℝ)≤(8822534591389/2500000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell31 (p : ℝ) (ha : (407/128 : ℝ)≤p) (hb : p≤(509/160 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(407/128:ℚ), (509/160:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(160/509:ℚ), (128/407:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(102/12617:ℚ), (130/15779:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(242529919949/10000000000000:ℚ), (247163952089/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(7783296047911/10000000000000:ℚ), (7787930080051/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(5924020545851/10000000000000:ℚ), (5925544139501/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5924020545851,5925544139501)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5924020545851,5925544139501)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(4965873723/2000000000000:ℚ), (3112828367/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (24829368615,24902626936)) (right:=powerIntervalFromScaled (607/4000:ℚ) (24829368615,24902626936)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(11326385195987/1250000000000:ℚ), (5669329398699/625000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (90611081567896,90709270379184)) (right:=powerIntervalFromScaled (2:ℚ) (90611081567896,90709270379184)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(180228734763/400000000000:ℚ), (4516021801093/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7783296047911/10000000000000:ℚ) (4505718369075,4507483021422)) (right:=powerIntervalFromScaled (7787930080051/10000000000000:ℚ) (4514258004156,4516021801093)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(25924020545851/10000000000000:ℚ), (25925544139501/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(4965873723/1000000000000:ℚ), (3112828367/625000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(45330370152563/5000000000000:ℚ), (2836221113533/312500000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(580228734763/400000000000:ℚ), (14516021801093/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7252859184537/10000000000000:ℚ), (7258010900547/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(1349099442749/1000000000000:ℚ), (843326817429/625000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25924020545851/10000000000000:ℚ) (13490994427490,13492979687463)) (right:=powerIntervalFromScaled (25925544139501/10000000000000:ℚ) (13491243659723,13493229078864)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(399932717651/200000000000:ℚ), (20010267520363/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45330370152563/5000000000000:ℚ) (19996635882550,20003446500549)) (right:=powerIntervalFromScaled (2836221113533/312500000000:ℚ) (20003451230360,20010267520363)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(903921407441/1000000000000:ℚ), (9041680413119/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7252859184537/10000000000000:ℚ) (9039214074410,9039662551587)) (right:=powerIntervalFromScaled (7258010900547/10000000000000:ℚ) (9041232827472,9041680413119)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(7409877860101/5000000000000:ℚ), (14832314717727/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(353117454383/250000000000:ℚ), (14127095342189/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14124698175320,14127095342189)) (right:=powerIntervalFromScaled (3:ℚ) (14124698175320,14127095342189)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(508378785107/312500000000:ℚ), (16270882060367/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5422707041141/10000000000000:ℚ), (338976709591/625000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(2009417838179/5000000000000:ℚ), (4020183525097/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5167685282273/10000000000000:ℚ), (2590122139899/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(958319586881/10000000000000:ℚ), (96078592559/1000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-97522531567/1000000000000:ℚ), (-194994912563/2000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-775608883869/2500000000000:ℚ), (-15500572151/50000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1196741658953/10000000000000:ℚ), (-298944008033/2500000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(1190731100141/1250000000000:ℚ), (1190804562361/1250000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨25924020545851, 20000000000000, 1⟩ ⟨25925544139501, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10723178157841/10000000000000:ℚ), (-536081241663/500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-11738605571/2500000000000:ℚ), (-1463009131/312500000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-11738605571/1250000000000:ℚ), (-1463009131/156250000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(6280681571627/1000000000000:ℚ), (62874875013987/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(31356453435851/5000000000000:ℚ), (62781242429603/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(99703723034307/5000000000000:ℚ), (7988913099167/400000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(5492768758323/2500000000000:ℚ), (440593859717/200000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(11022696591079/5000000000000:ℚ), (1378514613829/625000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨45330370152563, 40000000000000, 3⟩ ⟨2836221113533, 2500000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-21289696993/2500000000000:ℚ), (-3925049077/2500000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(6573618221/250000000000:ℚ), (132249026711/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(105673165717/10000000000000:ℚ), (106333071679/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(682607079/125000000000:ℚ), (6885391079/1250000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(5979816474903/10000000000000:ℚ), (2990582161821/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(886194194097/1000000000000:ℚ), (887145116267/1000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(1329558255661/1250000000000:ℚ), (10707477961533/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(2356493613761/2500000000000:ℚ), (9499086781111/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(2370145755341/2500000000000:ℚ), (9554169909743/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(1335248558831/5000000000000:ℚ), (1341746539919/5000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(8832315511259/2500000000000:ℚ), (1431069870333/400000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-2506051879771/10000000000000:ℚ), (-100003993373/400000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨7783296047911, 5000000000000, -1⟩ ⟨7787930080051, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-282934623093/2500000000000:ℚ), (-1126474574803/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-3600343078859/10000000000000:ℚ), (-447729640571/1250000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(279/128:ℚ), (349/160:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(2894479627487/5000000000000:ℚ), (2899372333003/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7783296047911/10000000000000:ℚ) (5788959254974,5791226485123)) (right:=powerIntervalFromScaled (7787930080051/10000000000000:ℚ) (5796479883300,5798744666006)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(8683438882461/5000000000000:ℚ), (8698116999009/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-20996577076877/10000000000000:ℚ), (-2094871488949/1000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7252859184537/5000000000000:ℚ), (7258010900547/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-289493791933/200000000000:ℚ), (-721572176473/500000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-3211893315901/10000000000000:ℚ), (-1602396411689/5000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7252859184537, 5000000000000, -1⟩ ⟨7258010900547, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-1408737096659/1250000000000:ℚ), (-11219550213559/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2874958760643/10000000000000:ℚ), (288235777677/1000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(2212069919949/10000000000000:ℚ), (2216703952089/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(999768677699/5000000000000:ℚ), (2004272870529/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-1129397417817/5000000000000:ℚ), (-2243390976277/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(616163925009/10000000000000:ℚ), (638966800493/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(91837643059/10000000000000:ℚ), (46155479741/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(91837643059/5000000000000:ℚ), (46155479741/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(33374364672763/10000000000000:ℚ), (6957569676331/2000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (7783296047911/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14832314717727/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9041680413119/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (8832315511259/2500000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(6957569676331/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(7783296047911/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14832314717727/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9041680413119/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(8832315511259/2500000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (6957569676331/2000000000000 : ℝ)≤(8832315511259/2500000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell32 (p : ℝ) (ha : (509/160 : ℝ)≤p) (hb : p≤(2037/640 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(509/160:ℚ), (2037/640:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(640/2037:ℚ), (160/509:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(130/15779:ℚ), (530/63147:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(30895494011/1250000000000:ℚ), (983568103/39062500000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(1899088517/2441406250:ℚ), (972912005989/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(1184499468791/2000000000000:ℚ), (2962010272927/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5922497343955,5924020545854)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5922497343955,5924020545854)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(1547270363/625000000000:ℚ), (12414684309/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (24756325808,24829368618)) (right:=powerIntervalFromScaled (607/4000:ℚ) (24756325808,24829368618)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(90709270379181/10000000000000:ℚ), (9080756559073/1000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (90709270379181,90807565590730)) (right:=powerIntervalFromScaled (2:ℚ) (90709270379181,90807565590730)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(2247716690083/5000000000000:ℚ), (112642959227/250000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1899088517/2441406250:ℚ) (4495433380166,4497198185230)) (right:=powerIntervalFromScaled (972912005989/1250000000000:ℚ) (4503954407584,4505718369080)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(5184499468791/2000000000000:ℚ), (12962010272927/5000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(1547270363/312500000000:ℚ), (12414684309/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(90758783030797/10000000000000:ℚ), (45428612163983/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(7247716690083/5000000000000:ℚ), (362642959227/250000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7247716690083/10000000000000:ℚ), (362642959227/500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(1348876238913/1000000000000:ℚ), (13490994427493/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5184499468791/2000000000000:ℚ) (13488762389130,13490745249303)) (right:=powerIntervalFromScaled (12962010272927/5000000000000:ℚ) (13489011408386,13490994427493)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(19996623696231/10000000000000:ℚ), (10005124298173/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (90758783030797/10000000000000:ℚ) (19996623696231,20003430958427)) (right:=powerIntervalFromScaled (45428612163983/5000000000000:ℚ) (20003435667743,20010248596346)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(903764732167/1000000000000:ℚ), (180802212213/200000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7247716690083/10000000000000:ℚ) (9037647321670,9038096270099)) (right:=powerIntervalFromScaled (362642959227/500000000000:ℚ) (9039662551585,9040110610650)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(7411100717483/5000000000000:ℚ), (7417377524743/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(7061151884123/5000000000000:ℚ), (14124698175323/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14122303768246,14124698175323)) (right:=powerIntervalFromScaled (3:ℚ) (14122303768246,14124698175323)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16265363365077/10000000000000:ℚ), (16268121123429/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5421787788359/10000000000000:ℚ), (5422707041143/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(2009409987343/5000000000000:ℚ), (80403329597/200000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(2582622475257/5000000000000:ℚ), (2588899282517/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(19197787787/200000000000:ℚ), (96235267833/1000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-974974562817/10000000000000:ℚ), (-974723874437/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-775790306429/2500000000000:ℚ), (-193802520347/625000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-59854596271/500000000000:ℚ), (-149515789809/1250000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(595328826247/625000000000:ℚ), (952584880113/1000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨5184499468791, 4000000000000, 1⟩ ⟨12962010272927, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-214458814531/200000000000:ℚ), (-1340173442303/1250000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-23408146099/5000000000000:ℚ), (-5834821057/1250000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-23408146099/2500000000000:ℚ), (-5834821057/625000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(31437437506987/5000000000000:ℚ), (15735752015683/2500000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(31390621214789/5000000000000:ℚ), (3142482546291/500000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(39944565495819/2000000000000:ℚ), (200038654587337/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(219820524957/100000000000:ℚ), (2204069379373/1000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(11028100790881/5000000000000:ℚ), (22067042179819/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨90758783030797, 80000000000000, 3⟩ ⟨45428612163983, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-84989684119/10000000000000:ℚ), (-60577297/39062500000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(263182160131/10000000000000:ℚ), (132367674129/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(105768172211/10000000000000:ℚ), (10642801731/1000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(54631851743/10000000000000:ℚ), (55106283531/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(119596670403/200000000000:ℚ), (2990590012657/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(4431714849161/5000000000000:ℚ), (4436467029121/5000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(2127279570861/2000000000000:ℚ), (5353716469259/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9427496462501/10000000000000:ℚ), (2375158659913/2500000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(2370532078561/2500000000000:ℚ), (9555740923183/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(2667975539881/10000000000000:ℚ), (2680959798007/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(35368409184251/10000000000000:ℚ), (35816448765529/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-502400324171/2000000000000:ℚ), (-313256484971/1250000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨1899088517, 1220703125, -1⟩ ⟨972912005989, 625000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-9054697477/80000000000:ℚ), (-1126578927273/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-360242553919/1000000000000:ℚ), (-3583929212387/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(349/160:ℚ), (1397/640:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(1444795628607/2500000000000:ℚ), (2894479627489/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1899088517/2441406250:ℚ) (5779182514428,5781451290250)) (right:=powerIntervalFromScaled (972912005989/1250000000000:ℚ) (5786692912436,5788959254978)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(4334386885821/2500000000000:ℚ), (8683438882467/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-5242325826031/2500000000000:ℚ), (-20921476755671/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7247716690083/5000000000000:ℚ), (362642959227/250000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-904134027687/625000000000:ℚ), (-1442291668937/1000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-1609493065151/5000000000000:ℚ), (-401486664487/1250000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7247716690083, 5000000000000, -1⟩ ⟨362642959227, 250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-1406781390887/1250000000000:ℚ), (-2800982639767/2500000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(57593363361/200000000000:ℚ), (288705803499/1000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(277087994011/1250000000000:ℚ), (542317733/2441406250:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(125211178347/625000000000:ℚ), (2008109994983/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-1129988708719/5000000000000:ℚ), (-224457175587/1000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(154922687653/2500000000000:ℚ), (8031078489/125000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(46069381989/5000000000000:ℚ), (92612267749/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(46069381989/2500000000000:ℚ), (92612267749/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(33456191370429/10000000000000:ℚ), (6973029063787/2000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1899088517/2441406250 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(7417377524743/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(180802212213/200000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (35368409184251/10000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(6973029063787/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(1899088517/2441406250 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (7417377524743/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (180802212213/200000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(35368409184251/10000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (6973029063787/2000000000000 : ℝ)≤(35368409184251/10000000000000 : ℝ)).trans h114Lo))


end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalConstruction

theorem solution : ∀ p : ℝ, (1013/320:ℝ)≤p → p≤(2037/640:ℝ) →
    let t : ℝ := 3393/4000
    let q : ℝ := 401523/500000-3*(1/(31/10)-1/p)
    let b := HlawkaSchatten.DiagonalConstruction.cyclicB p t/HlawkaSchatten.DiagonalConstruction.cyclicA p t
    let c := (3:ℝ)^(1/p)*|2-t|/3/HlawkaSchatten.DiagonalConstruction.cyclicA p t
    let u := p*(t^p*Real.log t)/(t^p+2)-Real.log (t^p+2)
    let v := p*(2*(|1-t|^p*Real.log |1-t|)+2^p*Real.log 2)/(2*|1-t|^p+2^p)-Real.log (2*|1-t|^p+2^p)
    let cyclic := (c*(Real.log 3+u)*(2-b)+(1-c)*b*(v-u))/(2-b)^2
    let average := (1+q^p)/2
    let root := HlawkaSchatten.DiagonalConstruction.scalarEnvelopeRoot p q
    let logRate := (p*(q^p*Real.log q)-3*q^(p-1))/(2*average)-Real.log average
    let envelope := (3*(1-root)+(1-q)*root*logRate)/(2*(1-root)^2)
    0<q ∧ b<2 ∧ root<1 ∧ (33/10:ℝ)≤cyclic ∧ envelope≤cyclic := by
  intro p hpL hpU
  by_cases cut0 : p≤(2027/640 : ℝ)
  · exact lower310RateCell22 p hpL cut0
  by_cases cut1 : p≤(507/160 : ℝ)
  · exact lower310RateCell23 p (le_of_not_ge cut0) cut1
  by_cases cut2 : p≤(2029/640 : ℝ)
  · exact lower310RateCell24 p (le_of_not_ge cut1) cut2
  by_cases cut3 : p≤(203/64 : ℝ)
  · exact lower310RateCell25 p (le_of_not_ge cut2) cut3
  by_cases cut4 : p≤(2031/640 : ℝ)
  · exact lower310RateCell26 p (le_of_not_ge cut3) cut4
  by_cases cut5 : p≤(127/40 : ℝ)
  · exact lower310RateCell27 p (le_of_not_ge cut4) cut5
  by_cases cut6 : p≤(2033/640 : ℝ)
  · exact lower310RateCell28 p (le_of_not_ge cut5) cut6
  by_cases cut7 : p≤(1017/320 : ℝ)
  · exact lower310RateCell29 p (le_of_not_ge cut6) cut7
  by_cases cut8 : p≤(407/128 : ℝ)
  · exact lower310RateCell30 p (le_of_not_ge cut7) cut8
  by_cases cut9 : p≤(509/160 : ℝ)
  · exact lower310RateCell31 p (le_of_not_ge cut8) cut9
  exact lower310RateCell32 p (le_of_not_ge cut9) hpU

#print axioms solution
