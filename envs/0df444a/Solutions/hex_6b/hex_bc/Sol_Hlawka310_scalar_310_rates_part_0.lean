-- Prove2me | solution 1 for Hlawka310.scalar_310_rates_part_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:47:54.934371+00:00
-- url     : https://prove2.me/submissions/fa25c918-13bb-43e1-9180-ac945542aade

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

theorem lower310RateCell0 (p : ℝ) (ha : (31/10 : ℝ)≤p) (hb : p≤(993/320 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(31/10:ℚ), (993/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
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
  have h12 : (⟨(320/993:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(0:ℚ), (10/30783:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(0:ℚ), (9745638827/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(8020714361173/10000000000000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(1500170556951/2500000000000:ℚ), (48030153961/80000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (6000682227804,6003769245125)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (6000682227804,6003769245125)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(28770008909/10000000000000:ℚ), (7235007371/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (28770008909,28940029484)) (right:=powerIntervalFromScaled (607/4000:ℚ) (28770008909,28940029484)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(42870938501451/5000000000000:ℚ), (134262191381/15625000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85741877002902,85927802483840)) (right:=powerIntervalFromScaled (2:ℚ) (85741877002902,85927802483840)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(1008767581997/2000000000000:ℚ), (2533175717211/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8020714361173/10000000000000:ℚ) (5043837909985,5047315535806)) (right:=powerIntervalFromScaled (401523/500000:ℚ) (5062879905116,5066351434422)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(6500170556951/2500000000000:ℚ), (208030153961/80000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(28770008909/5000000000000:ℚ), (7235007371/1250000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(1072492712759/125000000000:ℚ), (10748210317851/1250000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(3008767581997/2000000000000:ℚ), (7533175717211/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(470119934687/625000000000:ℚ), (7533175717211/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13606024121857/10000000000000:ℚ), (13610769478959/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6500170556951/2500000000000:ℚ) (13606024121857,13610248234788)) (right:=powerIntervalFromScaled (208030153961/80000000000:ℚ) (13606544679488,13610769478959)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(3998073083549/2000000000000:ℚ), (1000916370451/500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1072492712759/125000000000:ℚ) (19990365417745,20004328591646)) (right:=powerIntervalFromScaled (10748210317851/1250000000000:ℚ) (20004340371255,20018327409020)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(4561167492093/5000000000000:ℚ), (1825515292067/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (470119934687/625000000000:ℚ) (9122334984186,9123178901611)) (right:=powerIntervalFromScaled (7533175717211/10000000000000:ℚ) (9126736569806,9127576460335)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(2937433544613/2000000000000:ℚ), (3678210333477/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(8905024209/6250000000:ℚ), (7126562307133/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14248038734400,14253124614266)) (right:=powerIntervalFromScaled (3:ℚ) (14248038734400,14253124614266)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(3282035722469/2000000000000:ℚ), (16416036274481/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(683757442181/1250000000000:ℚ), (2736006045747/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(1004730031227/2500000000000:ℚ), (4021756864817/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(1321789666523/2500000000000:ℚ), (1062566455387/2000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(174484707933/2000000000000:ℚ), (438832507907/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-4940497969/50000000000:ℚ), (-987591532873/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-3066196552011/10000000000000:ℚ), (-1530766875953/5000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-47171016901/400000000000:ℚ), (-1177342301051/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(9555376842141/10000000000000:ℚ), (4778282027433/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨6500170556951, 5000000000000, 1⟩ ⟨208030153961, 160000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10735839477391/10000000000000:ℚ), (-1341589892899/1250000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-13641757241/2500000000000:ℚ), (-433971613/80000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-13641757241/1250000000000:ℚ), (-433971613/40000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(2377269612019/400000000000:ℚ), (59560614023391/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(59322606242547/10000000000000:ℚ), (59452121120141/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(36780015870379/2000000000000:ℚ), (92243681675469/5000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(5346822689357/2500000000000:ℚ), (21502169799871/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(1343391949279/625000000000:ℚ), (4303191414679/2000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨1072492712759, 1000000000000, 3⟩ ⟨10748210317851, 10000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-128666315967/10000000000000:ℚ), (7898611407/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(25028340929/1000000000000:ℚ), (25340374349/1000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(25146725763/2500000000000:ℚ), (6369551531/625000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(1661934113/312500000000:ℚ), (27072287171/5000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(5978243135183/10000000000000:ℚ), (1495269968773/2500000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8780345961569/10000000000000:ℚ), (4399933960383/5000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(424162113089/400000000000:ℚ), (5371869044399/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(4655362620889/5000000000000:ℚ), (9454347615673/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(4681953566697/5000000000000:ℚ), (1901698438003/2000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(2795404676043/10000000000000:ℚ), (564523736057/2000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(8293634558927/2500000000000:ℚ), (17007362603891/5000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-2205576026169/10000000000000:ℚ), (-438686562991/2000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨8020714361173, 5000000000000, -1⟩ ⟨401523, 250000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1117422326391/10000000000000:ℚ), (-1106331958507/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-3467501156583/10000000000000:ℚ), (-3429629071371/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(21/10:ℚ), (673/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(3144257283617/5000000000000:ℚ), (6308918087409/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8020714361173/10000000000000:ℚ) (6288514567234,6292850372829)) (right:=powerIntervalFromScaled (401523/500000:ℚ) (6304595135417,6308918087409)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(9432771850851/5000000000000:ℚ), (18926754262227/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-2239425541881/1000000000000:ℚ), (-22295172773073/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(470119934687/312500000000:ℚ), (7533175717211/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-14885998873963/10000000000000:ℚ), (-14797990654947/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-1423819037001/5000000000000:ℚ), (-2832683980969/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨470119934687, 312500000000, -1⟩ ⟨7533175717211, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-6026657446497/5000000000000:ℚ), (-2390070516189/2000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(523454123799/2000000000000:ℚ), (1316497523721/5000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(98477/500000:ℚ), (1979285638827/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(71867214579/400000000000:ℚ), (451652025131/2500000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-435512326477/2000000000000:ℚ), (-2147096383073/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(43970898661/1000000000000:ℚ), (485898664369/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(9514035407/1250000000000:ℚ), (77029587999/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(9514035407/625000000000:ℚ), (77029587999/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(28541564224367/10000000000000:ℚ), (15959929317017/5000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (8020714361173/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(3678210333477/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(1825515292067/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (8293634558927/2500000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(15959929317017/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(8020714361173/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (3678210333477/2500000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (1825515292067/2000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(8293634558927/2500000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (15959929317017/5000000000000 : ℝ)≤(8293634558927/2500000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell1 (p : ℝ) (ha : (993/320 : ℝ)≤p) (hb : p≤(497/160 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(993/320:ℚ), (497/160:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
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
  have h12 : (⟨(160/497:ℚ), (320/993:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(10/30783:ℚ), (10/15407:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(4872819413/5000000000000:ℚ), (19471668723/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(8010988331277/10000000000000:ℚ), (4010357180587/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(5997596797769/10000000000000:ℚ), (6000682227807/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5997596797769,6000682227807)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5997596797769,6000682227807)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(7150246799/2500000000000:ℚ), (1798125557/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (28600987196,28770008912)) (right:=powerIntervalFromScaled (607/4000:ℚ) (28600987196,28770008912)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(85927802483837/10000000000000:ℚ), (86114131131649/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85927802483837,86114131131649)) (right:=powerIntervalFromScaled (2:ℚ) (85927802483837,86114131131649)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(2510700735567/5000000000000:ℚ), (504383790999/1000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8010988331277/10000000000000:ℚ) (5021401471134,5024882680378)) (right:=powerIntervalFromScaled (4010357180587/5000000000000:ℚ) (5040362680271,5043837909990)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(25997596797769/10000000000000:ℚ), (26000682227807/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(7150246799/1250000000000:ℚ), (1798125557/312500000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(85985004458229/10000000000000:ℚ), (86171671149473/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(7510700735567/5000000000000:ℚ), (1504383790999/1000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7510700735567/10000000000000:ℚ), (1504383790999/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(3400322541961/2500000000000:ℚ), (13606024121861/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25997596797769/10000000000000:ℚ) (13601290167844,13605503790034)) (right:=powerIntervalFromScaled (26000682227807/10000000000000:ℚ) (13601809815204,13606024121861)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(9995170234479/5000000000000:ℚ), (156392766343/78125000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85985004458229/10000000000000:ℚ) (19990340468958,20004289533797)) (right:=powerIntervalFromScaled (86171671149473/10000000000000:ℚ) (20004301211511,20018274091904)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9118791960343/10000000000000:ℚ), (9124021198847/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7510700735567/10000000000000:ℚ) (9118791960343,9119638265326)) (right:=powerIntervalFromScaled (1504383790999/2000000000000:ℚ) (9123178901609,9124021198847)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(1836533976597/1250000000000:ℚ), (7358961482651/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(2848592979399/2000000000000:ℚ), (14248038734403/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14242964896995,14248038734403)) (right:=powerIntervalFromScaled (3:ℚ) (14242964896995,14248038734403)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16404334820113/10000000000000:ℚ), (16410178612349/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(341756975419/625000000000:ℚ), (109401190749/200000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(4018890131113/10000000000000:ℚ), (12567878373/31250000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(2641038517349/5000000000000:ℚ), (663466023403/1250000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(875978801153/10000000000000:ℚ), (881208039657/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-7900732263/80000000000:ℚ), (-493541866591/5000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-3067706198993/10000000000000:ℚ), (-306304420953/1000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1179996067659/10000000000000:ℚ), (-1178063014921/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(2388547524751/2500000000000:ℚ), (9555376842143/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨25997596797769, 20000000000000, 1⟩ ⟨26000682227807, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-5367686454901/5000000000000:ℚ), (-429290124557/400000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-54246451631/10000000000000:ℚ), (-53927757661/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-54246451631/5000000000000:ℚ), (-53927757661/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(59560614023379/10000000000000:ℚ), (59689767200277/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(59452121120117/10000000000000:ℚ), (11916382336991/2000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(184487363350863/10000000000000:ℚ), (2891817393303/156250000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(5352320573859/2500000000000:ℚ), (4304850929241/2000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(2151587821291/1000000000000:ℚ), (269219548713/125000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨85985004458229, 80000000000000, 3⟩ ⟨86171671149473, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-32070400401/2500000000000:ℚ), (1675286659/2000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(250749976879/10000000000000:ℚ), (253869772757/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(20154732149/2000000000000:ℚ), (102099341651/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(6653677989/1250000000000:ℚ), (27095777679/5000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(18682121627/31250000000:ℚ), (5981109868887/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8783449887463/10000000000000:ℚ), (8802951429729/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10603971512321/10000000000000:ℚ), (10743749343097/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(1862789047731/2000000000000:ℚ), (9457670364047/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9367174662567/10000000000000:ℚ), (1902372383881/2000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(174377111253/625000000000:ℚ), (1408598925473/5000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(33249970922069/10000000000000:ℚ), (34092282277821/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-2217709523497/10000000000000:ℚ), (-2205576026167/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨8010988331277, 5000000000000, -1⟩ ⟨4010357180587, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1118576736797/10000000000000:ℚ), (-1107508270249/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-868644747169/2500000000000:ℚ), (-859184150279/2500000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(673/320:ℚ), (337/160:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(3134071142963/5000000000000:ℚ), (3144257283619/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8010988331277/10000000000000:ℚ) (6268142285926,6272487828698)) (right:=powerIntervalFromScaled (4010357180587/5000000000000:ℚ) (6284181749035,6288514567238)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(9402213428889/5000000000000:ℚ), (9432771850857/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-2234012269039/1000000000000:ℚ), (-11120581729447/5000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7510700735567/5000000000000:ℚ), (1504383790999/1000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-14872196002031/10000000000000:ℚ), (-14784234975121/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-2862563245713/10000000000000:ℚ), (-2847638073997/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7510700735567, 5000000000000, -1⟩ ⟨1504383790999, 1000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-6012278964017/5000000000000:ℚ), (-46569030193/39062500000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2627936403459/10000000000000:ℚ), (2643624118971/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(989642819413/5000000000000:ℚ), (1989011668723/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(902434698527/5000000000000:ℚ), (1814778463019/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-2182190875513/10000000000000:ℚ), (-2151706046613/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(222872763973/5000000000000:ℚ), (245959036179/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(38366943003/5000000000000:ℚ), (19413190229/2500000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(38366943003/2500000000000:ℚ), (19413190229/1250000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(14350601404507/5000000000000:ℚ), (32053509730991/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (8010988331277/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(7358961482651/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9124021198847/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (33249970922069/10000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(32053509730991/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(8010988331277/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (7358961482651/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9124021198847/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(33249970922069/10000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (32053509730991/10000000000000 : ℝ)≤(33249970922069/10000000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell2 (p : ℝ) (ha : (497/160 : ℝ)≤p) (hb : p≤(199/64 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(497/160:ℚ), (199/64:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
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
  have h12 : (⟨(64/199:ℚ), (160/497:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(10/15407:ℚ), (6/6169:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(9735834361/5000000000000:ℚ), (29178148809/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(8001281851191/10000000000000:ℚ), (4005494165639/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(29972564771/50000000000:ℚ), (1499399199443/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5994512954200,5997596797772)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5994512954200,5997596797772)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(14216479237/5000000000000:ℚ), (28600987199/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (28432958474,28600987199)) (right:=powerIntervalFromScaled (607/4000:ℚ) (28432958474,28600987199)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(43057065565823/5000000000000:ℚ), (86300863820571/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (86114131131646,86300863820571)) (right:=powerIntervalFromScaled (2:ℚ) (86114131131646,86300863820571)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(624880249153/1250000000000:ℚ), (5021401471139/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8001281851191/10000000000000:ℚ) (4999041993224,5002526654195)) (right:=powerIntervalFromScaled (4005494165639/5000000000000:ℚ) (5017922673655,5021401471139)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(129972564771/50000000000:ℚ), (6499399199443/2500000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(14216479237/2500000000000:ℚ), (28600987199/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(43085498524297/5000000000000:ℚ), (86358065794969/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(1874880249153/1250000000000:ℚ), (15021401471139/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(1874880249153/2500000000000:ℚ), (751070073557/1000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(3399141894181/2500000000000:ℚ), (1700161270981/1250000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (129972564771/50000000000:ℚ) (13596567576724,13600770745892)) (right:=powerIntervalFromScaled (6499399199443/2500000000000:ℚ) (13597086316277,13601290167848)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(9995157923949/5000000000000:ℚ), (1000911058073/500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (43085498524297/5000000000000:ℚ) (19990315847898,20004250832634)) (right:=powerIntervalFromScaled (86358065794969/10000000000000:ℚ) (20004262409333,20018221161460)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(4557632973829/5000000000000:ℚ), (9120482947499/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1874880249153/2500000000000:ℚ) (9115265947658,9116114618503)) (right:=powerIntervalFromScaled (751070073557/1000000000000:ℚ) (9119638265324,9120482947499)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(293947347659/200000000000:ℚ), (736149805769/500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(222467235307/156250000000:ℚ), (7121482448499/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14237903059648,14242964896998)) (right:=powerIntervalFromScaled (3:ℚ) (14237903059648,14242964896998)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16398504848949/10000000000000:ℚ), (8202167410059/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5466168282983/10000000000000:ℚ), (2734055803353/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(2009430067121/5000000000000:ℚ), (4021685308333/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(263850194231/500000000000:ℚ), (106052652341/200000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(879517052501/10000000000000:ℚ), (442367026171/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-15423183331/156250000000:ℚ), (-30830506081/312500000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-3069213482869/10000000000000:ℚ), (-3064552304451/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-147589487841/1250000000000:ℚ), (-1178782919163/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(4776501912661/5000000000000:ℚ), (4777095049503/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨129972564771, 100000000000, 1⟩ ⟨6499399199443, 5000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-5367453000867/5000000000000:ℚ), (-2146357348897/2000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-53927757667/10000000000000:ℚ), (-26805468001/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-53927757667/5000000000000:ℚ), (-26805468001/2500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(11937953440053/2000000000000:ℚ), (29909600218561/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(59581911684931/10000000000000:ℚ), (29855989282559/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(46269078292829/2500000000000:ℚ), (92833466675457/5000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(4286254247767/2000000000000:ℚ), (21546336901059/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(10768742834533/5000000000000:ℚ), (4311834230801/2000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨43085498524297, 40000000000000, 3⟩ ⟨86358065794969, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-12789991517/1000000000000:ℚ), (8851231993/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(251216884947/10000000000000:ℚ), (254336142197/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(25240138099/2500000000000:ℚ), (51142996323/5000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(26638461359/5000000000000:ℚ), (6779813011/1250000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(5978314691667/10000000000000:ℚ), (2990569932879/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8786548735431/10000000000000:ℚ), (880602990091/1000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(2120777365863/2000000000000:ℚ), (10743757233727/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9317156841077/10000000000000:ℚ), (73913943319/78125000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(1874086752759/2000000000000:ℚ), (237880581223/250000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(2784676999829/10000000000000:ℚ), (2811791267141/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(266603965189/80000000000:ℚ), (34169935146893/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-2229833327511/10000000000000:ℚ), (-443541904699/2000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨8001281851191, 5000000000000, -1⟩ ⟨4005494165639, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-279922208779/2500000000000:ℚ), (-138580287959/1250000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-3481532471689/10000000000000:ℚ), (-3443720155781/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(337/160:ℚ), (135/64:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(6247801397573/10000000000000:ℚ), (6268142285931/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8001281851191/10000000000000:ℚ) (6247801397573,6252156525957)) (right:=powerIntervalFromScaled (4005494165639/5000000000000:ℚ) (6263799753725,6268142285931)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(18743404192719/10000000000000:ℚ), (18804426857793/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-11142979664741/5000000000000:ℚ), (-44374248697/20000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(1874880249153/1250000000000:ℚ), (751070073557/500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-7429127586799/5000000000000:ℚ), (-14770342428519/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-1438729708049/5000000000000:ℚ), (-715640811427/2500000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨1874880249153, 1250000000000, -1⟩ ⟨751070073557, 500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-1199569192789/1000000000000:ℚ), (-11892883012421/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2638551157503/10000000000000:ℚ), (1327101078513/5000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(994505834361/5000000000000:ℚ), (1998718148809/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1813037033339/10000000000000:ℚ), (1822927479307/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-1093363822433/5000000000000:ℚ), (-539055933367/2500000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(451823512637/10000000000000:ℚ), (248989211779/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(19338756141/2500000000000:ℚ), (39137717169/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(19338756141/1250000000000:ℚ), (39137717169/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(1443056549153/500000000000:ℚ), (3218785246109/1000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (8001281851191/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(736149805769/500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9120482947499/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (266603965189/80000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(3218785246109/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(8001281851191/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (736149805769/500000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9120482947499/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(266603965189/80000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (3218785246109/1000000000000 : ℝ)≤(266603965189/80000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell3 (p : ℝ) (ha : (199/64 : ℝ)≤p) (hb : p≤(249/80 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(199/64:ℚ), (249/80:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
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
  have h12 : (⟨(80/249:ℚ), (64/199:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(6/6169:ℚ), (10/7719:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(3647268601/1250000000000:ℚ), (9716284493/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(1997898715507/2500000000000:ℚ), (1000160231399/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(5991430696281/10000000000000:ℚ), (5994512954203/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5991430696281,5994512954203)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5991430696281,5994512954203)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(28265916907/10000000000000:ℚ), (28432958477/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (28265916907,28432958477)) (right:=powerIntervalFromScaled (607/4000:ℚ) (28265916907,28432958477)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(10787607977571/1250000000000:ℚ), (86488001426743/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (86300863820568,86488001426743)) (right:=powerIntervalFromScaled (2:ℚ) (86300863820568,86488001426743)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(2488379675449/5000000000000:ℚ), (4999041993229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1997898715507/2500000000000:ℚ) (4976759350898,4980247332919)) (right:=powerIntervalFromScaled (1000160231399/1250000000000:ℚ) (4995559759604,4999041993229)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(25991430696281/10000000000000:ℚ), (25994512954203/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(28265916907/5000000000000:ℚ), (28432958477/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(43178697827191/5000000000000:ℚ), (86544867343697/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(7488379675449/5000000000000:ℚ), (14999041993229/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7488379675449/10000000000000:ℚ), (1499904199323/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13591856308493/10000000000000:ℚ), (1699570947091/1250000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25991430696281/10000000000000:ℚ) (13591856308493,13596049062182)) (right:=powerIntervalFromScaled (25994512954203/10000000000000:ℚ) (13592374142692,13596567576728)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(4997572887839/2500000000000:ℚ), (4003633722857/2000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (43178697827191/5000000000000:ℚ) (19990291551356,20004212484851)) (right:=powerIntervalFromScaled (86544867343697/10000000000000:ℚ) (20004223961412,20018168614285)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9111756903581/10000000000000:ℚ), (2279240415991/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7488379675449/10000000000000:ℚ) (9111756903581,9112607918714)) (right:=powerIntervalFromScaled (1499904199323/2000000000000:ℚ) (9116114618501,9116961663964)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14702454452969/10000000000000:ℚ), (7364030401711/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(2846570636031/2000000000000:ℚ), (14237903059651/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14232853180155,14237903059651)) (right:=powerIntervalFromScaled (3:ℚ) (14232853180155,14237903059651)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16392688650243/10000000000000:ℚ), (8199252424477/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5464229550081/10000000000000:ℚ), (1093233656597/2000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(401883013433/1000000000000:ℚ), (4021649551703/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(2635969598289/5000000000000:ℚ), (5297545547031/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(220759584009/2500000000000:ℚ), (888243096419/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-493288097297/5000000000000:ℚ), (-123258614621/1250000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-1535359202837/5000000000000:ℚ), (-3066058038697/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-590717464067/5000000000000:ℚ), (-589751007087/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(1910363604193/2000000000000:ℚ), (2388250956331/2500000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨25991430696281, 20000000000000, 1⟩ ⟨25994512954203, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-5367219376729/5000000000000:ℚ), (-10731320035139/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-53610936009/10000000000000:ℚ), (-10659195129/2000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-53610936009/5000000000000:ℚ), (-10659195129/1000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(5981920043711/1000000000000:ℚ), (59948914341217/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(14927994641273/2500000000000:ℚ), (59842322389927/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(11604183334427/625000000000:ℚ), (23282403554831/1250000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(5363314401231/2500000000000:ℚ), (862736663269/400000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(336860836773/156250000000:ℚ), (21580778840817/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨43178697827191, 40000000000000, 3⟩ ⟨86544867343697, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-127521235893/10000000000000:ℚ), (9323028253/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(251684133223/10000000000000:ℚ), (254802851543/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(25286894473/2500000000000:ℚ), (102472777369/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(13331097013/2500000000000:ℚ), (10857084109/2000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(5978350448297/10000000000000:ℚ), (598116986567/1000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8789642516997/10000000000000:ℚ), (8809103345719/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(5301899399623/5000000000000:ℚ), (10743761781711/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9320360076753/10000000000000:ℚ), (1183036348211/1250000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(1874736892961/2000000000000:ℚ), (9518576206233/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(2779334289241/10000000000000:ℚ), (2806398882287/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(33401112450437/10000000000000:ℚ), (34247683853937/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-1120973729361/5000000000000:ℚ), (-557458331877/2500000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨1997898715507, 1250000000000, -1⟩ ⟨1000160231399, 625000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1120758949277/10000000000000:ℚ), (-1109734386361/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-27906897837/80000000000:ℚ), (-3450580357591/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(135/64:ℚ), (169/80:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(1245498410973/2000000000000:ℚ), (6247801397577/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1997898715507/2500000000000:ℚ) (6227492054865,6231856617986)) (right:=powerIntervalFromScaled (1000160231399/1250000000000:ℚ) (6243449302889,6247801397577)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(3736495232919/2000000000000:ℚ), (18743404192731/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-5557941605589/2500000000000:ℚ), (-11066528261093/5000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7488379675449/5000000000000:ℚ), (1499904199323/1000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-371104420881/250000000000:ℚ), (-14756313458003/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-1446163252919/5000000000000:ℚ), (-2877459416093/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7488379675449, 5000000000000, -1⟩ ⟨1499904199323, 1000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-11966717419147/10000000000000:ℚ), (-2372797390433/2000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(662278752027/2500000000000:ℚ), (2664729289257/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(249839768601/1250000000000:ℚ), (502101284493/2500000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1821183389071/10000000000000:ℚ), (91552763243/500000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-2191172093343/10000000000000:ℚ), (-2160649596543/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(91588582953/2000000000000:ℚ), (252039846357/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(7797567029/1000000000000:ℚ), (39448789917/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(7797567029/500000000000:ℚ), (39448789917/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(7255338435737/2500000000000:ℚ), (3232288294793/1000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1997898715507/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(7364030401711/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(2279240415991/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (33401112450437/10000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(3232288294793/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(1997898715507/2500000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (7364030401711/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (2279240415991/2500000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(33401112450437/10000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (3232288294793/1000000000000 : ℝ)≤(33401112450437/10000000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell4 (p : ℝ) (ha : (249/80 : ℝ)≤p) (hb : p≤(997/320 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(249/80:ℚ), (997/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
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
  have h12 : (⟨(320/997:ℚ), (80/249:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(10/7719:ℚ), (50/30907:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(38865137971/10000000000000:ℚ), (48532694859/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(7981927305141/10000000000000:ℚ), (7991594862029/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(5988350023197/10000000000000:ℚ), (1497857674071/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5988350023197,5991430696284)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5988350023197,5991430696284)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(14049928349/5000000000000:ℚ), (2826591691/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (28099856698,28265916910)) (right:=powerIntervalFromScaled (607/4000:ℚ) (28099856698,28265916910)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(4324400071337/500000000000:ℚ), (86675544828199/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (86488001426740,86675544828199)) (right:=powerIntervalFromScaled (2:ℚ) (86488001426740,86675544828199)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(4954553418097/10000000000000:ℚ), (4976759350903/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7981927305141/10000000000000:ℚ) (4954553418097,4958044591510)) (right:=powerIntervalFromScaled (7991594862029/10000000000000:ℚ) (4973273811735,4976759350903)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(25988350023197/10000000000000:ℚ), (6497857674071/2500000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(14049928349/2500000000000:ℚ), (2826591691/500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(10818025142517/1250000000000:ℚ), (86732076662019/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(14954553418097/10000000000000:ℚ), (14976759350903/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(934659588631/1250000000000:ℚ), (1872094918863/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13587156323331/10000000000000:ℚ), (849491019281/625000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25988350023197/10000000000000:ℚ) (13587156323331,13591338698908)) (right:=powerIntervalFromScaled (6497857674071/2500000000000:ℚ) (13587673254621,13591856308496)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(19990267576151/10000000000000:ℚ), (20018116447003/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10818025142517/1250000000000:ℚ) (19990267576151,20004174487177)) (right:=powerIntervalFromScaled (86732076662019/10000000000000:ℚ) (20004185864467,20018116447003)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(4554132392793/5000000000000:ℚ), (9113457305937/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (934659588631/1250000000000:ℚ) (9108264785586,9109118123557)) (right:=powerIntervalFromScaled (1872094918863/2500000000000:ℚ) (9112607918712,9113457305937)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14707533042161/10000000000000:ℚ), (14733117048657/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(1422781521651/1000000000000:ℚ), (7116426590079/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14227815216510,14232853180158)) (right:=powerIntervalFromScaled (3:ℚ) (14227815216510,14232853180158)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(3277377235123/2000000000000:ℚ), (16392688650247/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5462295391871/10000000000000:ℚ), (5464229550083/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(4018800131411/10000000000000:ℚ), (4021613809433/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5266882951343/10000000000000:ℚ), (5292466957839/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(886542694063/10000000000000:ℚ), (445867607207/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-98606891697/1000000000000:ℚ), (-61597618761/625000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-614444193887/2000000000000:ℚ), (-3067561414297/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-73884571517/625000000000:ℚ), (-18440942193/156250000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(2387658171451/2500000000000:ℚ), (1193977252621/1250000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨25988350023197, 20000000000000, 1⟩ ⟨6497857674071, 5000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-268349279131/250000000000:ℚ), (-2682713246539/2500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-13323993913/2500000000000:ℚ), (-52982865659/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-13323993913/1250000000000:ℚ), (-52982865659/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(11989782868241/2000000000000:ℚ), (60078909521169/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(59842322389901/10000000000000:ℚ), (59972943789851/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(93129614219283/5000000000000:ℚ), (37370640599051/2000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(21475241410901/10000000000000:ℚ), (5397623426343/2500000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(4316140372539/2000000000000:ℚ), (2160238695403/1000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨10818025142517, 10000000000000, 3⟩ ⟨86732076662019, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-127145543129/10000000000000:ℚ), (9791842677/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(252151721441/10000000000000:ℚ), (127634950263/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(50667368563/5000000000000:ℚ), (102659695709/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(26685909967/5000000000000:ℚ), (10866460949/2000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(5978386190567/10000000000000:ℚ), (5981199868589/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(1099091405457/1250000000000:ℚ), (4406085887767/5000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10603707443027/10000000000000:ℚ), (10743763007917/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9323554973289/10000000000000:ℚ), (473379425707/500000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9376926793223/10000000000000:ℚ), (1904384163777/2000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(1387002801157/5000000000000:ℚ), (1400510324991/5000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(16738410681269/5000000000000:ℚ), (17162764218901/5000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-2254051937579/10000000000000:ℚ), (-14012171617/62500000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨7981927305141, 5000000000000, -1⟩ ⟨7991594862029, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1121787405777/10000000000000:ℚ), (-1110784844479/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-873767221531/2500000000000:ℚ), (-86432945711/250000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(169/80:ℚ), (677/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(3103607204557/5000000000000:ℚ), (622749205487/1000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7981927305141/10000000000000:ℚ) (6207214409114,6211588256782)) (right:=powerIntervalFromScaled (7991594862029/10000000000000:ℚ) (6223130548529,6227492054870)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(9310821613671/5000000000000:ℚ), (1868247616461/1000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-11088772525367/5000000000000:ℚ), (-11039480527891/5000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(934659588631/625000000000:ℚ), (1872094918863/1250000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-1482996143763/1000000000000:ℚ), (-14742148510551/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-2907164436301/10000000000000:ℚ), (-2892326505833/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨934659588631, 625000000000, -1⟩ ⟨1872094918863, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-11937634931797/10000000000000:ℚ), (-47339936297/40000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2659628082189/10000000000000:ℚ), (1337602821621/5000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(2008405137971/10000000000000:ℚ), (2018072694859/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1829308579337/10000000000000:ℚ), (229895241811/1250000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-1097762187719/5000000000000:ℚ), (-1082491895167/5000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(464103706751/10000000000000:ℚ), (127555463227/2500000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(78595794839/10000000000000:ℚ), (79519169263/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(78595794839/5000000000000:ℚ), (79519169263/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(29181875958489/10000000000000:ℚ), (8114649358041/2500000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (7981927305141/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14733117048657/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9113457305937/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (16738410681269/5000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(8114649358041/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(7981927305141/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14733117048657/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9113457305937/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(16738410681269/5000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (8114649358041/2500000000000 : ℝ)≤(16738410681269/5000000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell5 (p : ℝ) (ha : (997/320 : ℝ)≤p) (hb : p≤(499/160 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(997/320:ℚ), (499/160:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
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
  have h12 : (⟨(160/499:ℚ), (320/997:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(50/30907:ℚ), (30/15469:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(24266347429/5000000000000:ℚ), (11636175577/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(1594455824423/2000000000000:ℚ), (3990963652571/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(2992635467067/5000000000000:ℚ), (7485437529/12500000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5985270934134,5988350023200)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5985270934134,5988350023200)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(27934772081/10000000000000:ℚ), (28099856701/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (27934772081,28099856701)) (right:=powerIntervalFromScaled (607/4000:ℚ) (27934772081,28099856701)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(21668886207049/2500000000000:ℚ), (86863494904881/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (86675544828196,86863494904881)) (right:=powerIntervalFromScaled (2:ℚ) (86675544828196,86863494904881)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(4932424068061/10000000000000:ℚ), (2477276709051/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1594455824423/2000000000000:ℚ) (4932424068061,4935918304220)) (right:=powerIntervalFromScaled (3990963652571/5000000000000:ℚ) (4951064702974,4954553418102)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(12992635467067/5000000000000:ℚ), (32485437529/12500000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(27934772081/5000000000000:ℚ), (28099856701/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(43365707186179/5000000000000:ℚ), (86919694618283/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(14932424068061/10000000000000:ℚ), (7477276709051/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(746621203403/1000000000000:ℚ), (7477276709051/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(2716493516321/2000000000000:ℚ), (6793578161667/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12992635467067/5000000000000:ℚ) (13582467581605,13586639616261)) (right:=powerIntervalFromScaled (32485437529/12500000000:ℚ) (13582983612421,13587156323334)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(9995121959567/5000000000000:ℚ), (5004516164069/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (43365707186179/5000000000000:ℚ) (19990243919134,20004136836371)) (right:=powerIntervalFromScaled (86919694618283/10000000000000:ℚ) (20004148115249,20018064656276)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(4552394775587/5000000000000:ℚ), (9109969831139/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (746621203403/1000000000000:ℚ) (9104789551174,9105645190656)) (right:=powerIntervalFromScaled (7477276709051/10000000000000:ℚ) (9109118123556,9109969831139)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(7356301584903/5000000000000:ℚ), (3684541217567/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(7111394563451/5000000000000:ℚ), (14227815216513/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14222789126902,14227815216513)) (right:=powerIntervalFromScaled (3:ℚ) (14222789126902,14227815216513)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16381097376909/10000000000000:ℚ), (16386886175619/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5460365792303/10000000000000:ℚ), (5462295391873/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(4018770125523/10000000000000:ℚ), (402157808149/1000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(1315458782433/2500000000000:ℚ), (2643698415097/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(890030168861/10000000000000:ℚ), (447605224413/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-492780950089/5000000000000:ℚ), (-492527572041/5000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-3073721176181/10000000000000:ℚ), (-1198852513/3906250000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-591435275771/5000000000000:ℚ), (-73808611131/625000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(9549447819709/10000000000000:ℚ), (9550632685807/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨12992635467067, 10000000000000, 1⟩ ⟨32485437529, 25000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10733503237349/10000000000000:ℚ), (-2146077119561/2000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-10596573133/2000000000000:ℚ), (-52671595171/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-10596573133/1000000000000:ℚ), (-52671595171/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(60078909521157/10000000000000:ℚ), (60209186586907/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(59972943789827/10000000000000:ℚ), (12020768679313/2000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(186853202995179/10000000000000:ℚ), (93724430796519/5000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(5374305668461/2500000000000:ℚ), (1350785518067/625000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(21602310593331/10000000000000:ℚ), (21623995490227/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨43365707186179, 40000000000000, 3⟩ ⟨86919694618283, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-126772816383/10000000000000:ℚ), (10257695741/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(63154912333/2500000000000:ℚ), (255737288877/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(20304405997/2000000000000:ℚ), (102846747557/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(53419218381/10000000000000:ℚ), (54379156703/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(597842191851/1000000000000:ℚ), (5981229874477/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(879581492687/1000000000000:ℚ), (4407617600851/5000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(5301806390711/5000000000000:ℚ), (1074376093309/1000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(4663370779079/5000000000000:ℚ), (1894175591521/2000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9380160776539/10000000000000:ℚ), (2381314278577/2500000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(43260795207/156250000000:ℚ), (559131304799/2000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(33552622419919/10000000000000:ℚ), (17201734468693/5000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-2266146784473/10000000000000:ℚ), (-2254051937577/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨1594455824423, 1000000000000, -1⟩ ⟨3990963652571, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-561387264847/5000000000000:ℚ), (-277948500689/2500000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-875413266121/2500000000000:ℚ), (-865983297459/2500000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(677/320:ℚ), (339/160:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(3093484305121/5000000000000:ℚ), (6207214409119/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1594455824423/2000000000000:ℚ) (6186968610242,6191351592956)) (right:=powerIntervalFromScaled (3990963652571/5000000000000:ℚ) (6202843641266,6207214409119)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(9280452915363/5000000000000:ℚ), (18621643227357/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-22123296291841/10000000000000:ℚ), (-11012419510281/5000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(746621203403/500000000000:ℚ), (7477276709051/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-462987794861/312500000000:ℚ), (-7363924018587/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-584394625909/2000000000000:ℚ), (-363395554537/1250000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨746621203403, 500000000000, -1⟩ ⟨7477276709051, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-1488555624907/1250000000000:ℚ), (-11805874907629/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2670090506583/10000000000000:ℚ), (1342815673239/5000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(1009036347429/5000000000000:ℚ), (405544175577/2000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(367482543713/2000000000000:ℚ), (1847247602351/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-2199784647261/10000000000000:ℚ), (-1084613235453/5000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(235152929661/5000000000000:ℚ), (129101218893/2500000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(19803842537/2500000000000:ℚ), (80140174769/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(19803842537/1250000000000:ℚ), (80140174769/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(916959449251/312500000000:ℚ), (32594992272787/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1594455824423/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(3684541217567/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9109969831139/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (33552622419919/10000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(32594992272787/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(1594455824423/2000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (3684541217567/2500000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9109969831139/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(33552622419919/10000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (32594992272787/10000000000000 : ℝ)≤(33552622419919/10000000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell6 (p : ℝ) (ha : (499/160 : ℝ)≤p) (hb : p≤(999/320 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(499/160:ℚ), (999/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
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
  have h12 : (⟨(320/999:ℚ), (160/499:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(30/15469:ℚ), (70/30969:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(14545219471/2500000000000:ℚ), (6780974523/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(796265025477/1000000000000:ℚ), (1993069780529/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(239287737131/400000000000:ℚ), (5985270934137/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5982193428275,5985270934137)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5982193428275,5985270934137)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(6942664331/2500000000000:ℚ), (6983693021/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (27770657324,27934772084)) (right:=powerIntervalFromScaled (607/4000:ℚ) (27770657324,27934772084)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(43431747452439/5000000000000:ℚ), (17410370507727/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (86863494904878,87051852538635)) (right:=powerIntervalFromScaled (2:ℚ) (86863494904878,87051852538635)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(245518558667/500000000000:ℚ), (2466212034033/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (796265025477/1000000000000:ℚ) (4910371173340,4913868344608)) (right:=powerIntervalFromScaled (1993069780529/2500000000000:ℚ) (4928932305547,4932424068066)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(1039287737131/400000000000:ℚ), (25985270934137/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(6942664331/1250000000000:ℚ), (6983693021/1250000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(43459518109763/5000000000000:ℚ), (87107722082803/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(745518558667/500000000000:ℚ), (7466212034033/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(745518558667/1000000000000:ℚ), (7466212034033/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(6788895021933/5000000000000:ℚ), (13582467581609/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1039287737131/400000000000:ℚ) (13577790043866,13581951774616)) (right:=powerIntervalFromScaled (25985270934137/10000000000000:ℚ) (13578305176633,13582467581609)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(3998044115437/2000000000000:ℚ), (20018013238791/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (43459518109763/5000000000000:ℚ) (19990220577185,20004099529221)) (right:=powerIntervalFromScaled (87107722082803/10000000000000:ℚ) (20004110710540,20018013238791)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(910133115787/1000000000000:ℚ), (9106499197313/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (745518558667/1000000000000:ℚ) (9101331157870,9102189077655)) (right:=powerIntervalFromScaled (7466212034033/10000000000000:ℚ) (9105645190654,9106499197313)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(7358832427567/5000000000000:ℚ), (14743204287383/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(7108887434857/5000000000000:ℚ), (2844557825381/2000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14217774869714,14222789126905)) (right:=powerIntervalFromScaled (3:ℚ) (14217774869714,14222789126905)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16375322206193/10000000000000:ℚ), (16381097376913/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5458440735397/10000000000000:ℚ), (1092073158461/2000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(2009370058349/5000000000000:ℚ), (4021542367841/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5256795712617/10000000000000:ℚ), (2641167572433/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(893500802687/10000000000000:ℚ), (89866884213/1000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-246263786021/2500000000000:ℚ), (-984548648551/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-1537609513969/5000000000000:ℚ), (-767640274417/2500000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1183587150341/10000000000000:ℚ), (-590827223901/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(2387065855637/2500000000000:ℚ), (9549447819711/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨1039287737131, 800000000000, 1⟩ ⟨25985270934137, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-2683258742513/2500000000000:ℚ), (-214598357407/200000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-26335797589/5000000000000:ℚ), (-1636317293/312500000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-26335797589/2500000000000:ℚ), (-1636317293/156250000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(12041837317379/2000000000000:ℚ), (754246826871/125000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(60103843396539/10000000000000:ℚ), (3764688865183/625000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(46862215398239/2500000000000:ℚ), (188046208815891/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(2689900176341/1250000000000:ℚ), (1081732017489/500000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(10811959871001/5000000000000:ℚ), (21645604446017/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨43459518109763, 40000000000000, 3⟩ ⟨87107722082803, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-126403035289/10000000000000:ℚ), (5360303889/5000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(253087916629/10000000000000:ℚ), (64051254083/2500000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(2542736409/250000000000:ℚ), (25758483201/2500000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(13366645853/2500000000000:ℚ), (54425976437/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(5978457632159/10000000000000:ℚ), (2990629941651/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8798893578073/10000000000000:ℚ), (1763658727109/2000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10603514835061/10000000000000:ℚ), (1074375557783/1000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(4664959929361/5000000000000:ℚ), (9474159143383/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(4691693221067/5000000000000:ℚ), (476429255991/500000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(1381695058209/5000000000000:ℚ), (2790306458269/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(33628515657577/10000000000000:ℚ), (17240752695771/5000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-2278232019731/10000000000000:ℚ), (-226614678447/1000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨796265025477, 500000000000, -1⟩ ⟨1993069780529, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-280930161169/2500000000000:ℚ), (-1112762184501/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-1754057693799/5000000000000:ℚ), (-27112711429/78125000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(339/160:ℚ), (679/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(770844350849/1250000000000:ℚ), (3093484305123/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (796265025477/1000000000000:ℚ) (6166754806792,6171146775741)) (right:=powerIntervalFromScaled (1993069780529/2500000000000:ℚ) (6182588730334,6186968610246)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(2312533052547/1250000000000:ℚ), (9280452915369/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-689656913073/312500000000:ℚ), (-2746336435411/1250000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(745518558667/500000000000:ℚ), (7466212034033/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-14801121287843/10000000000000:ℚ), (-7356706246467/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-734188127081/2500000000000:ℚ), (-146098656477/500000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨745518558667, 500000000000, -1⟩ ⟨7466212034033, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-11879148158303/10000000000000:ℚ), (-1177665998461/1000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2680502408061/10000000000000:ℚ), (269600652639/1000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(506930219471/2500000000000:ℚ), (203734974523/1000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(922747960267/5000000000000:ℚ), (1855312381959/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-2203953066523/10000000000000:ℚ), (-2173377795911/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(238274670769/5000000000000:ℚ), (522628730479/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(1995859211/250000000000:ℚ), (40380284391/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(1995859211/125000000000:ℚ), (40380284391/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(14751918811529/5000000000000:ℚ), (32732063940093/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (796265025477/1000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14743204287383/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9106499197313/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (33628515657577/10000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(32732063940093/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(796265025477/1000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14743204287383/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9106499197313/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(33628515657577/10000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (32732063940093/10000000000000 : ℝ)≤(33628515657577/10000000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell7 (p : ℝ) (ha : (999/320 : ℝ)≤p) (hb : p≤(25/8 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(999/320:ℚ), (25/8:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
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
  have h12 : (⟨(8/25:ℚ), (320/999:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(70/30969:ℚ), (2/775:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(67809745229/10000000000000:ℚ), (77419354839/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(7953040645161/10000000000000:ℚ), (7962650254771/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(5979117504809/10000000000000:ℚ), (2991096714139/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5979117504809,5982193428278)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5979117504809,5982193428278)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(27607506729/10000000000000:ℚ), (27770657327/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (27607506729,27770657327)) (right:=powerIntervalFromScaled (607/4000:ℚ) (27607506729,27770657327)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(10881481567329/1250000000000:ℚ), (43620309306611/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (87051852538632,87240618613222)) (right:=powerIntervalFromScaled (2:ℚ) (87051852538632,87240618613222)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(4888394605807/10000000000000:ℚ), (982074234669/2000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7953040645161/10000000000000:ℚ) (4888394605807,4891894585549)) (right:=powerIntervalFromScaled (7962650254771/10000000000000:ℚ) (4906876490994,4910371173345)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(25979117504809/10000000000000:ℚ), (12991096714139/5000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(27607506729/5000000000000:ℚ), (27770657327/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(8710706755209/1000000000000:ℚ), (21824039981969/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(14888394605807/10000000000000:ℚ), (2982074234669/2000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7444197302903/10000000000000:ℚ), (7455185586673/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(212080057357/156250000000:ℚ), (1357779004387/1000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25979117504809/10000000000000:ℚ) (13573123670848,13577275134534)) (right:=powerIntervalFromScaled (12991096714139/5000000000000:ℚ) (13573637907981,13577790043870)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(3998039509443/2000000000000:ℚ), (20017962191269/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8710706755209/1000000000000:ℚ) (19990197547215,20004062562546)) (right:=powerIntervalFromScaled (21824039981969/2500000000000:ℚ) (20004073647151,20017962191269)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(1137236195403/1250000000000:ℚ), (9103045362227/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7444197302903/10000000000000:ℚ) (9097889563224,9098749742227)) (right:=powerIntervalFromScaled (7455185586673/10000000000000:ℚ) (9102189077653,9103045362227)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14722718117327/10000000000000:ℚ), (3687058829771/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(7106386201761/5000000000000:ℚ), (14217774869717/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14212772403522,14217774869717)) (right:=powerIntervalFromScaled (3:ℚ) (14212772403522,14217774869717)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(4092390153939/2500000000000:ℚ), (16375322206197/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(1364130051313/2500000000000:ℚ), (5458440735399/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(2009355052487/5000000000000:ℚ), (4021506668449/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(1312941170229/2500000000000:ℚ), (5277281882673/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(896954637773/10000000000000:ℚ), (112763804597/1250000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-984548648553/10000000000000:ℚ), (-984042413451/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-3076714526729/10000000000000:ℚ), (-768014352373/2500000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-296075735267/2500000000000:ℚ), (-118237030987/1000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(9547079494193/10000000000000:ℚ), (190965268451/200000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨25979117504809, 20000000000000, 1⟩ ⟨12991096714139, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-5366283181809/5000000000000:ℚ), (-10729449804063/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-26181076691/5000000000000:ℚ), (-52054529527/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-26181076691/2500000000000:ℚ), (-52054529527/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(15084936537417/2500000000000:ℚ), (30235294411033/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(7529377730363/1250000000000:ℚ), (15091619940753/2500000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(37609241763163/2000000000000:ℚ), (188645249259413/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(10770588819209/5000000000000:ℚ), (21656709904349/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(5411382326339/2500000000000:ℚ), (5416803454509/2500000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨8710706755209, 8000000000000, 3⟩ ⟨21824039981969, 20000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-63018089809/5000000000000:ℚ), (11180598993/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(253556523063/10000000000000:ℚ), (256673082619/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(101897016141/10000000000000:ℚ), (103221251337/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(26756957523/5000000000000:ℚ), (54472763959/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(5978493331551/10000000000000:ℚ), (2990644947513/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(4400983604337/5000000000000:ℚ), (8821347088351/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(2120682724889/2000000000000:ℚ), (10743746962611/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9333089902237/10000000000000:ℚ), (9477432098661/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9386603817283/10000000000000:ℚ), (476595243131/500000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(2758103226371/10000000000000:ℚ), (2784970406919/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(16852250555271/5000000000000:ℚ), (2159977364943/625000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-1145153831809/5000000000000:ℚ), (-142389501233/625000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨7953040645161, 5000000000000, -1⟩ ⟨7962650254771, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1124626072953/10000000000000:ℚ), (-1113689711601/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-3514456477979/10000000000000:ℚ), (-869200017101/2500000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(679/320:ℚ), (17/8:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(1229314629187/2000000000000:ℚ), (1541688701699/2500000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7953040645161/10000000000000:ℚ) (6146573145935,6150973952994)) (right:=powerIntervalFromScaled (7962650254771/10000000000000:ℚ) (6162365963586,6166754806796)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(3687943887561/2000000000000:ℚ), (4625066105097/2500000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-22014720898367/10000000000000:ℚ), (-21916519506209/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7444197302903/5000000000000:ℚ), (7455185586673/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-14786497457411/10000000000000:ℚ), (-459338823029/312500000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-2951502496079/10000000000000:ℚ), (-2936752508319/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7444197302903, 5000000000000, -1⟩ ⟨7455185586673, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-2962436237273/2500000000000:ℚ), (-11747339840849/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2690863913319/10000000000000:ℚ), (338291413791/1250000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(2037349745229/10000000000000:ℚ), (2046959354839/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(14828466387/80000000000:ℚ), (931678193087/5000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-2208029792543/10000000000000:ℚ), (-2177437924583/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(60354265097/1250000000000:ℚ), (105778677149/2000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(40226381111/5000000000000:ℚ), (16276064803/2000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(40226381111/2500000000000:ℚ), (16276064803/1000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(14832643105691/5000000000000:ℚ), (32869809012001/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (7953040645161/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(3687058829771/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9103045362227/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (16852250555271/5000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(32869809012001/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(7953040645161/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (3687058829771/2500000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9103045362227/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(16852250555271/5000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (32869809012001/10000000000000 : ℝ)≤(16852250555271/5000000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell8 (p : ℝ) (ha : (25/8 : ℝ)≤p) (hb : p≤(1001/320 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(25/8:ℚ), (1001/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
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
  have h12 : (⟨(320/1001:ℚ), (8/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(2/775:ℚ), (90/31031:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(38709677419/5000000000000:ℚ), (8700976443/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(794345023557/1000000000000:ℚ), (3976520322581/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(149401079073/250000000000:ℚ), (1494779376203/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5976043162920,5979117504812)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5976043162920,5979117504812)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(3430664329/1250000000000:ℚ), (6901876683/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (27445314632,27607506732)) (right:=powerIntervalFromScaled (607/4000:ℚ) (27445314632,27607506732)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(87240618613219/10000000000000:ℚ), (43714897007159/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (87240618613219,87429794014318)) (right:=powerIntervalFromScaled (2:ℚ) (87240618613219,87429794014318)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(4866494236649/10000000000000:ℚ), (1222098651453/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (794345023557/1000000000000:ℚ) (4866494236649,4869996899231)) (right:=powerIntervalFromScaled (3976520322581/5000000000000:ℚ) (4884897130183,4888394605812)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(649401079073/250000000000:ℚ), (6494779376203/2500000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(3430664329/625000000000:ℚ), (6901876683/1250000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(87295509242483/10000000000000:ℚ), (43742504513891/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(14866494236649/10000000000000:ℚ), (3722098651453/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(1858311779581/2500000000000:ℚ), (3722098651453/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(6784234211733/5000000000000:ℚ), (3393280917713/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (649401079073/250000000000:ℚ) (13568468423466,13572609656757)) (right:=powerIntervalFromScaled (6494779376203/2500000000000:ℚ) (13568981767372,13573123670852)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(19990174826163/10000000000000:ℚ), (20017911510459/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (87295509242483/10000000000000:ℚ) (19990174826163,20004025933197)) (right:=powerIntervalFromScaled (43742504513891/5000000000000:ℚ) (20004036921925,20017911510459)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(909446472481/1000000000000:ℚ), (1137451035459/1250000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1858311779581/2500000000000:ℚ) (9094464724810,9095327142064)) (right:=powerIntervalFromScaled (3722098651453/5000000000000:ℚ) (9098749742225,9099608283672)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(1840970371939/1250000000000:ℚ), (14753257984401/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(7103890843547/5000000000000:ℚ), (568510896141/400000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14207781687094,14212772403525)) (right:=powerIntervalFromScaled (3:ℚ) (14207781687094,14212772403525)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(1636381255811/1000000000000:ℚ), (204619507697/125000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(1363651046509/2500000000000:ℚ), (2728260102627/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(4018680090383/10000000000000:ℚ), (2010735491641/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5246742015599/10000000000000:ℚ), (659029628061/1250000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(112548964541/1250000000000:ℚ), (90553527519/1000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-984042413453/10000000000000:ℚ), (-491768219323/5000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-3078207674583/10000000000000:ℚ), (-192096960673/625000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1185017924123/10000000000000:ℚ), (-147885670587/1250000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(596618502157/625000000000:ℚ), (1909415898839/2000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨649401079073, 500000000000, 1⟩ ⟨6494779376203, 5000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-5366048709159/5000000000000:ℚ), (-1341122674901/1250000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-26027264767/5000000000000:ℚ), (-51748712947/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-26027264767/2500000000000:ℚ), (-51748712947/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(30235294411027/5000000000000:ℚ), (60601715217967/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(30183239881493/5000000000000:ℚ), (60498217792073/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(188645249259331/10000000000000:ℚ), (189245987530829/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(10781575686837/5000000000000:ℚ), (21678776969519/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(2166713928007/1000000000000:ℚ), (21688823602949/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨87295509242483, 80000000000000, 3⟩ ⟨43742504513891, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-5026889171/400000000000:ℚ), (11637689449/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(254025468363/10000000000000:ℚ), (128570743737/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(3190147163/312500000000:ℚ), (12926087881/1250000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(53561213299/10000000000000:ℚ), (54519519287/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(2989264508359/5000000000000:ℚ), (5981319909617/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(2201258957511/2500000000000:ℚ), (4412197785691/5000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10603309169933/10000000000000:ℚ), (10743735107767/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9336251715829/10000000000000:ℚ), (9480696850509/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(1173726616141/1250000000000:ℚ), (2383804092449/2500000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(110113207113/400000000000:ℚ), (2779648324239/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(33780578813683/10000000000000:ℚ), (34637866318837/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-2302373736347/10000000000000:ℚ), (-8946514311/39062500000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨794345023557, 500000000000, -1⟩ ⟨3976520322581, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1125491135333/10000000000000:ℚ), (-557288452257/5000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-1760338478857/5000000000000:ℚ), (-1741526413303/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(17/8:ℚ), (681/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(306321188673/500000000000:ℚ), (6146573145939/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (794345023557/1000000000000:ℚ) (6126423773460,6130833271195)) (right:=powerIntervalFromScaled (3976520322581/5000000000000:ℚ) (6142175487504,6146573145939)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(918963566019/500000000000:ℚ), (18439719437817/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-21960396395531/10000000000000:ℚ), (-10931162073493/5000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(1858311779581/1250000000000:ℚ), (3722098651453/2500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-3692934602799/2500000000000:ℚ), (-14684138032217/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-2966223016951/10000000000000:ℚ), (-1475751248037/5000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨1858311779581, 1250000000000, -1⟩ ⟨3722098651453, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-5910117957561/5000000000000:ℚ), (-5858957507633/5000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(337646893623/1250000000000:ℚ), (271660582557/1000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(1023479677419/5000000000000:ℚ), (205654976443/1000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1861599964569/10000000000000:ℚ), (93568986361/500000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-553003746563/2500000000000:ℚ), (-545351754431/2500000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(122290040683/2500000000000:ℚ), (267599403923/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(81070524283/10000000000000:ℚ), (40999706731/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(81070524283/5000000000000:ℚ), (40999706731/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(7456763135243/2500000000000:ℚ), (33008224171447/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (794345023557/1000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14753257984401/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(1137451035459/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (33780578813683/10000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(33008224171447/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(794345023557/1000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14753257984401/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (1137451035459/1250000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(33780578813683/10000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (33008224171447/10000000000000 : ℝ)≤(33780578813683/10000000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell9 (p : ℝ) (ha : (1001/320 : ℝ)≤p) (hb : p≤(501/160 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(1001/320:ℚ), (501/160:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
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
  have h12 : (⟨(160/501:ℚ), (320/1001:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(90/31031:ℚ), (50/15531:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(87009764429/10000000000000:ℚ), (48290515743/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(3966939484257/5000000000000:ℚ), (7943450235571/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(1493242600449/2500000000000:ℚ), (5976043162923/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5972970401796,5976043162923)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5972970401796,5976043162923)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(27284075401/10000000000000:ℚ), (5489062927/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (27284075401,27445314635)) (right:=powerIntervalFromScaled (607/4000:ℚ) (27284075401,27445314635)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(17485958802863/2000000000000:ℚ), (87619379629521/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (87429794014315,87619379629521)) (right:=powerIntervalFromScaled (2:ℚ) (87429794014315,87619379629521)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(4844669936393/10000000000000:ℚ), (2433247118327/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3966939484257/5000000000000:ℚ) (4844669936393,4848175157176)) (right:=powerIntervalFromScaled (7943450235571/10000000000000:ℚ) (4862994093302,4866494236654)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(6493242600449/2500000000000:ℚ), (25976043162923/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(27284075401/5000000000000:ℚ), (5489062927/1000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(87484362165117/10000000000000:ℚ), (87674270258791/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(14844669936393/10000000000000:ℚ), (7433247118327/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(1855583742049/2500000000000:ℚ), (7433247118327/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(2712764852563/2000000000000:ℚ), (13568468423469/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6493242600449/2500000000000:ℚ) (13563824262815,13567955302210)) (right:=powerIntervalFromScaled (25976043162923/10000000000000:ℚ) (13564336715892,13568468423469)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(9995076205499/5000000000000:ℚ), (2502232649143/1250000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (87484362165117/10000000000000:ℚ) (19990152410998,20003989638050)) (right:=powerIntervalFromScaled (87674270258791/10000000000000:ℚ) (20004000531732,20017861193144)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9091056600227/10000000000000:ℚ), (4548093959731/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1855583742049/2500000000000:ℚ) (9091056600227,9091921234886)) (right:=powerIntervalFromScaled (7433247118327/10000000000000:ℚ) (9095327142062,9096187919462)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14732799448773/10000000000000:ℚ), (14758272302321/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(3550700669847/2500000000000:ℚ), (14207781687097/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14202802679388,14207781687097)) (right:=powerIntervalFromScaled (3:ℚ) (14202802679388,14207781687097)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(3271615597197/2000000000000:ℚ), (8181906279057/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(1090538532399/2000000000000:ℚ), (2727302093019/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(4018650072961/10000000000000:ℚ), (804287062461/2000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5241727697679/10000000000000:ℚ), (5267200551227/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(451906040269/5000000000000:ℚ), (908943399773/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-122942054831/1250000000000:ℚ), (-983030724003/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-3079698473517/10000000000000:ℚ), (-3075042983521/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1185732099901/10000000000000:ℚ), (-1183799612679/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(596544565211/625000000000:ℚ), (4772948017257/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨6493242600449, 5000000000000, 1⟩ ⟨25976043162923, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-2146325626883/2000000000000:ℚ), (-2145702531211/2000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-51748712953/10000000000000:ℚ), (-10288938603/2000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-51748712953/5000000000000:ℚ), (-10288938603/1000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(12120343043591/2000000000000:ℚ), (60733125952619/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(60498217792049/10000000000000:ℚ), (60630236566589/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(189245987530753/10000000000000:ℚ), (47462107062283/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(4317024526629/2000000000000:ℚ), (10850420780963/5000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(4337749932569/2000000000000:ℚ), (10855216898723/5000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨87484362165117, 80000000000000, 3⟩ ⟨87674270258791, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-125311164301/10000000000000:ℚ), (12091899081/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(127247376133/5000000000000:ℚ), (257610230627/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(25568133869/2500000000000:ℚ), (51798143913/5000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(53608478191/10000000000000:ℚ), (10913248487/2000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(1195712937539/2000000000000:ℚ), (5981349927039/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(2202024863383/2500000000000:ℚ), (8827439095871/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(5301600745877/5000000000000:ℚ), (1342965004187/1250000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(233485133163/250000000000:ℚ), (4741976712939/5000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9393013804711/10000000000000:ℚ), (9538519668313/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(2747570925661/10000000000000:ℚ), (554868032937/2000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(1354269952081/400000000000:ℚ), (8679047717411/2500000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-2314430258061/10000000000000:ℚ), (-287796717043/1250000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨3966939484257, 2500000000000, -1⟩ ⟨7943450235571, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1407895189/12500000000:ℚ), (-27885602057/250000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-705355489689/2000000000000:ℚ), (-1744592978691/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(681/320:ℚ), (341/160:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(3053153416897/5000000000000:ℚ), (1225284754693/2000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3966939484257/5000000000000:ℚ) (6106306833794,6110724875456)) (right:=powerIntervalFromScaled (7943450235571/10000000000000:ℚ) (6122017447187,6126423773465)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(9159460250691/5000000000000:ℚ), (3675854264079/2000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-547651219221/250000000000:ℚ), (-5452026614691/2500000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(1855583742049/1250000000000:ℚ), (7433247118327/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-14756844620127/10000000000000:ℚ), (-14669300045867/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-2980913995773/10000000000000:ℚ), (-1483111508473/5000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨1855583742049, 1250000000000, -1⟩ ⟨7433247118327, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-11790621603181/10000000000000:ℚ), (-5844193025047/5000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(1355718120807/5000000000000:ℚ), (2726830199319/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(2056549764429/10000000000000:ℚ), (1033060515743/5000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(23370262887/125000000000:ℚ), (75175300667/400000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-88636352407/400000000000:ℚ), (-2185285237723/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(495527431439/10000000000000:ℚ), (135386240399/2500000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(20421906923/2500000000000:ℚ), (103272263/12500000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(20421906923/1250000000000:ℚ), (103272263/6250000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(5997828180629/2000000000000:ℚ), (3314730620149/1000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (3966939484257/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14758272302321/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(4548093959731/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (1354269952081/400000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(3314730620149/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(3966939484257/5000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14758272302321/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (4548093959731/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(1354269952081/400000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (3314730620149/1000000000000 : ℝ)≤(1354269952081/400000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell10 (p : ℝ) (ha : (501/160 : ℝ)≤p) (hb : p≤(1003/320 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(501/160:ℚ), (1003/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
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
  have h12 : (⟨(320/1003:ℚ), (160/501:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(50/15531:ℚ), (110/31093:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(19316206297/2000000000000:ℚ), (6633325829/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(495270424171/625000000000:ℚ), (1586775793703/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(373118701289/625000000000:ℚ), (5972970401799/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5969899220624,5972970401799)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5969899220624,5972970401799)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(339047293/125000000000:ℚ), (6821018851/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (27123783440,27284075404)) (right:=powerIntervalFromScaled (607/4000:ℚ) (27123783440,27284075404)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(43809689814759/5000000000000:ℚ), (87809376348351/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (87619379629518,87809376348351)) (right:=powerIntervalFromScaled (2:ℚ) (87619379629518,87809376348351)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(4822921574899/10000000000000:ℚ), (2422334968199/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (495270424171/625000000000:ℚ) (4822921574899,4826429230234)) (right:=powerIntervalFromScaled (1586775793703/2000000000000:ℚ) (4841167249882,4844669936398)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(1623118701289/625000000000:ℚ), (25972970401799/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(339047293/62500000000:ℚ), (6821018851/1250000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(43836813598199/5000000000000:ℚ), (87863944499159/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(14822921574899/10000000000000:ℚ), (7422334968199/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7411460787449/10000000000000:ℚ), (7422334968199/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(3389797787543/2500000000000:ℚ), (6781912131409/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1623118701289/625000000000:ℚ) (13559191150172,13563312031999)) (right:=powerIntervalFromScaled (25972970401799/10000000000000:ℚ) (13559702714809,13563824262818)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(19990130298719/10000000000000:ℚ), (20017811236133/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (43836813598199/5000000000000:ℚ) (19990130298719,20003953674015)) (right:=powerIntervalFromScaled (87863944499159/10000000000000:ℚ) (20003964473473,20017811236133)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9087665147097/10000000000000:ℚ), (4546392113717/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7411460787449/10000000000000:ℚ) (9087665147097,9088531978433)) (right:=powerIntervalFromScaled (7422334968199/10000000000000:ℚ) (9091921234884,9092784227434)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14737827556139/10000000000000:ℚ), (14763278291773/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(14197835339553/10000000000000:ℚ), (14202802679391/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14197835339553,14202802679391)) (right:=powerIntervalFromScaled (3:ℚ) (14197835339553,14202802679391)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(1635235685233/1000000000000:ℚ), (16358077985989/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5450785617443/10000000000000:ℚ), (5452692661997/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(2009310026371/5000000000000:ℚ), (2010699827743/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5236721708227/10000000000000:ℚ), (5262172443861/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(453607886283/5000000000000:ℚ), (912334852903/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-196606144801/2000000000000:ℚ), (-982525269389/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-1540593462777/5000000000000:ℚ), (-1538266124887/5000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-593222734401/5000000000000:ℚ), (-1184513054217/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(596470657541/625000000000:ℚ), (9544713043379/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨1623118701289, 1250000000000, 1⟩ ⟨25972970401799, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10731158512181/10000000000000:ℚ), (-10728043574873/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-25722346511/5000000000000:ℚ), (-51142459181/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-25722346511/2500000000000:ℚ), (-51142459181/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(60733125952607/10000000000000:ℚ), (1902025676331/312500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(60630236566563/10000000000000:ℚ), (6076253672423/1000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(3796968564981/200000000000:ℚ), (190452576045009/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(21607091433377/10000000000000:ℚ), (1357681481131/625000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(21710360450413/10000000000000:ℚ), (21732044398243/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨43836813598199, 40000000000000, 3⟩ ⟨87863944499159, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-62476482433/5000000000000:ℚ), (12543247683/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(509928749/20000000000:ℚ), (258079311809/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(10246049481/1000000000000:ℚ), (2594600139/250000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(2682785487/500000000000:ℚ), (27306466709/5000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(2989300172257/5000000000000:ℚ), (2990689973629/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(2202789522613/2500000000000:ℚ), (8830477673021/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10603090610007/10000000000000:ℚ), (1342962719983/1250000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(1868510152243/2000000000000:ℚ), (1185900231451/1250000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(1879241294191/2000000000000:ℚ), (4770907392513/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(2742325424941/10000000000000:ℚ), (1384522941447/5000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(8483252777609/2500000000000:ℚ), (17397305765109/5000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-46529544977/200000000000:ℚ), (-1157215129029/5000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨495270424171, 312500000000, -1⟩ ⟨1586775793703, 1000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-563550719261/5000000000000:ℚ), (-558115781259/5000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-441594821421/1250000000000:ℚ), (-1747600040067/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(341/160:ℚ), (683/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(760777808749/1250000000000:ℚ), (6106306833799/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (495270424171/625000000000:ℚ) (6086222469992,6090648909523)) (right:=powerIntervalFromScaled (1586775793703/2000000000000:ℚ) (6101891986372,6106306833799)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(2282333426247/1250000000000:ℚ), (18318920501397/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-4370335814553/2000000000000:ℚ), (-2175386749011/1000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7411460787449/5000000000000:ℚ), (7422334968199/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-14741816559139/10000000000000:ℚ), (-7327164424441/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-119823014323/400000000000:ℚ), (-372614249471/1250000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7411460787449, 5000000000000, -1⟩ ⟨7422334968199, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-11760902563371/10000000000000:ℚ), (-11658753490807/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(1360823658849/5000000000000:ℚ), (2737004558709/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(413224206297/2000000000000:ℚ), (129729575829/625000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1877621608751/10000000000000:ℚ), (117960304093/625000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-1109855714227/5000000000000:ℚ), (-534441589/2441406250:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(125483972311/2500000000000:ℚ), (109586362033/2000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(82304045799/10000000000000:ℚ), (83235488383/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(82304045799/5000000000000:ℚ), (83235488383/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(1206062219361/400000000000:ℚ), (4160881497727/1250000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (495270424171/625000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14763278291773/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(4546392113717/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (8483252777609/2500000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(4160881497727/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(495270424171/625000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14763278291773/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (4546392113717/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(8483252777609/2500000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (4160881497727/1250000000000 : ℝ)≤(8483252777609/2500000000000 : ℝ)).trans h114Lo))


end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalConstruction

theorem solution : ∀ p : ℝ, (31/10:ℝ)≤p → p≤(1003/320:ℝ) →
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
  by_cases cut0 : p≤(993/320 : ℝ)
  · exact lower310RateCell0 p hpL cut0
  by_cases cut1 : p≤(497/160 : ℝ)
  · exact lower310RateCell1 p (le_of_not_ge cut0) cut1
  by_cases cut2 : p≤(199/64 : ℝ)
  · exact lower310RateCell2 p (le_of_not_ge cut1) cut2
  by_cases cut3 : p≤(249/80 : ℝ)
  · exact lower310RateCell3 p (le_of_not_ge cut2) cut3
  by_cases cut4 : p≤(997/320 : ℝ)
  · exact lower310RateCell4 p (le_of_not_ge cut3) cut4
  by_cases cut5 : p≤(499/160 : ℝ)
  · exact lower310RateCell5 p (le_of_not_ge cut4) cut5
  by_cases cut6 : p≤(999/320 : ℝ)
  · exact lower310RateCell6 p (le_of_not_ge cut5) cut6
  by_cases cut7 : p≤(25/8 : ℝ)
  · exact lower310RateCell7 p (le_of_not_ge cut6) cut7
  by_cases cut8 : p≤(1001/320 : ℝ)
  · exact lower310RateCell8 p (le_of_not_ge cut7) cut8
  by_cases cut9 : p≤(501/160 : ℝ)
  · exact lower310RateCell9 p (le_of_not_ge cut8) cut9
  exact lower310RateCell10 p (le_of_not_ge cut9) hpU

#print axioms solution
