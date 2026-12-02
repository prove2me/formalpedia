-- Prove2me | solution 1 for Hlawka310.movingContactCell15Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:02:51.188331+00:00
-- url     : https://prove2.me/submissions/230c0a52-8a41-418f-ad4b-03f40ed02a6e

import Definitions.hex_2f.hex_03.Def_Hlawka310ClippedReplayCore

set_option Elab.async false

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

private theorem normalizedLogBoundsWithTerms_sound (n a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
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

private theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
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

private theorem LogWitness.real_pos {a : LogWitness} {x : ℚ} (ha : a.Valid x) : 0<(x:ℝ) := by
  rw [LogWitness.real_eq ha]
  have hn : 0<a.num := ha.1.trans_le ha.2.1
  have hn' : 0<(a.num:ℝ) := by exact_mod_cast hn
  have hd' : 0<(a.den:ℝ) := by exact_mod_cast ha.1
  exact mul_pos (div_pos hn' hd') (zpow_pos (by norm_num) _)

private theorem LogWitness.sound {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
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

private theorem rational_rpow_upper {x y p : ℚ} (a b : LogWitness)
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

private theorem rational_rpow_lower {x y p : ℚ} (a b : LogWitness)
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

private theorem RatInterval.contains_scale {x : ℝ} {I : RatInterval} (h : I.Contains x) (b : ℚ) :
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

private theorem PowerIntervalCertificate.sound {c : PowerIntervalCertificate} {x lo hi : ℚ}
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

private theorem RatInterval.point_contains (a : ℚ) : (RatInterval.point a).Contains (a:ℝ) :=
  ⟨le_rfl,le_rfl⟩

private theorem RatInterval.contains_add {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [RatInterval.add,RatInterval.Contains,Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

private theorem RatInterval.contains_sub {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.sub b).Contains (x-y) := by
  simp only [RatInterval.sub,RatInterval.Contains,Rat.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩

private theorem RatInterval.contains_mulNonneg {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (h₁ : 0≤a.lo) (h₂ : 0≤b.lo) :
    (a.mulNonneg b).Contains (x*y) := by
  have h₁' : (0:ℝ)≤a.lo := by exact_mod_cast h₁
  have h₂' : (0:ℝ)≤b.lo := by exact_mod_cast h₂
  simp only [RatInterval.mulNonneg,RatInterval.Contains,Rat.cast_mul]
  exact ⟨mul_le_mul ha.1 hb.1 h₂' (h₁'.trans ha.1),
    mul_le_mul ha.2 hb.2 (h₂'.trans hb.1) (h₁'.trans (ha.1.trans ha.2))⟩

private theorem RatInterval.contains_mul {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.mul b).Contains (x*y) := by
  have lo := RatInterval.contains_scale hb a.lo
  have hi := RatInterval.contains_scale hb a.hi
  simp only [RatInterval.mul,RatInterval.Contains,Rat.cast_min,Rat.cast_max] at ⊢
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (lo.1.trans (mul_le_mul_of_nonneg_right ha.1 hy)),
      (mul_le_mul_of_nonneg_right ha.2 hy).trans (hi.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (hi.1.trans (mul_le_mul_of_nonpos_right ha.2 hy)),
      (mul_le_mul_of_nonpos_right ha.1 hy).trans (lo.2.trans (le_max_left _ _))⟩

private theorem RatInterval.contains_reciprocal {a : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : 0<a.lo) : a.reciprocal.Contains (1/x) := by
  have h₁' : (0:ℝ)<a.lo := by exact_mod_cast h₁
  simp only [RatInterval.reciprocal,RatInterval.Contains,Rat.cast_div,Rat.cast_one]
  exact ⟨one_div_le_one_div_of_le (h₁'.trans_le ha.1) ha.2,one_div_le_one_div_of_le h₁' ha.1⟩

private theorem RatInterval.contains_divPos {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (hn : 0<b.lo) :
    (a.divPos b).Contains (x/y) := by
  simpa only [RatInterval.divPos,div_eq_mul_inv,one_mul] using
    RatInterval.contains_mul ha (RatInterval.contains_reciprocal hb hn)

private theorem RatInterval.contains_of_endpoints {a b : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : b.lo≤a.lo) (h₂ : a.hi≤b.hi) : b.Contains x := by
  exact ⟨(by exact_mod_cast h₁ : (b.lo:ℝ)≤a.lo).trans ha.1,
    ha.2.trans (by exact_mod_cast h₂)⟩

private theorem RatInterval.contains_rpow_of_certificates {a exponent : RatInterval} {x q : ℝ}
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

open Set

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 2700000

private noncomputable def minorWeightAxis (p A x : ℝ) : ℝ :=
  x^(p-2)/(x^p+A)^(2-1/p)

private noncomputable def minorWeightSignal (p A x : ℝ) : ℝ :=
  (p-2)*A-(p+1)*x^p

private noncomputable def logMinorWeightAxis (p A x : ℝ) : ℝ :=
  (p-2)*Real.log x-(2-1/p)*Real.log (x^p+A)

private theorem minorWeightAxis_pos {p A x : ℝ} (hA : 0<A) (hx : 0<x) :
    0<minorWeightAxis p A x := by
  exact div_pos (Real.rpow_pos_of_pos hx _)
    (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hx _) hA.le) _)

private theorem minorWeightAxis_log {p A x : ℝ} (hA : 0<A) (hx : 0<x) :
    Real.log (minorWeightAxis p A x)=logMinorWeightAxis p A x := by
  have hBase := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hx p) hA.le
  rw [minorWeightAxis,Real.log_div (Real.rpow_pos_of_pos hx _).ne'
    (Real.rpow_pos_of_pos hBase _).ne',Real.log_rpow hx,Real.log_rpow hBase]
  rfl

private theorem hasDerivAt_logMinorWeightAxis {p A x : ℝ} (hp : 2<p) (hA : 0<A) (hx : 0<x) :
    HasDerivAt (logMinorWeightAxis p A) (minorWeightSignal p A x/(x*(x^p+A))) x := by
  have hp₀ : 0<p := by linarith only [hp]
  have hBase := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hx p) hA.le
  have hFirst := (Real.hasDerivAt_log hx.ne').const_mul (p-2)
  have hSecond := (((Real.hasDerivAt_rpow_const (p:=p) (Or.inl hx.ne')).add_const A).log
    hBase.ne').const_mul (2-1/p)
  have formula : (p-2)*x⁻¹-(2-1/p)*(p*x^(p-1)/(x^p+A)) =
      minorWeightSignal p A x/(x*(x^p+A)) := by
    rw [minorWeightSignal,Real.rpow_sub hx p 1,Real.rpow_one]
    field_simp [hx.ne',hp₀.ne',hBase.ne']
    ring
  rw [←formula]
  exact hFirst.sub hSecond

private theorem minorWeightSignal_anti {p A : ℝ} (hp : 2<p) {x y : ℝ} (hx : 0≤x) (hxy : x≤y) :
    minorWeightSignal p A y≤minorWeightSignal p A x := by
  unfold minorWeightSignal
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx hxy (by linarith only [hp])) (by linarith only [hp])) _

private theorem minorWeightAxis_increasing_to_endpoint {p A x u : ℝ} (hp : 2<p) (hA : 0<A)
    (hx : 0≤x) (hxu : x≤u) (hSignal : 0≤minorWeightSignal p A u) :
    minorWeightAxis p A x≤minorWeightAxis p A u := by
  rcases lt_or_eq_of_le hx with hx' | h0
  · have hu := hx'.trans_le hxu
    let f := logMinorWeightAxis p A
    let f' (z : ℝ) := minorWeightSignal p A z/(z*(z^p+A))
    have hD (z : ℝ) (hz : z∈Icc x u) : HasDerivAt f (f' z) z :=
      hasDerivAt_logMinorWeightAxis hp hA (hx'.trans_le hz.1)
    have mono : MonotoneOn f (Icc x u) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc x u)
      · intro z hz
        exact (hD z hz).continuousAt.continuousWithinAt
      · intro z hz
        exact (hD z (interior_subset hz)).hasDerivWithinAt
      · intro z hz
        have hz' : z∈Icc x u := interior_subset hz
        have hz₀ := hx'.trans_le hz'.1
        have sign := hSignal.trans (minorWeightSignal_anti hp hz₀.le hz'.2)
        exact div_nonneg sign (mul_nonneg hz₀.le (add_nonneg (Real.rpow_nonneg hz₀.le _) hA.le))
    have H := mono (left_mem_Icc.mpr hxu) (right_mem_Icc.mpr hxu) hxu
    apply (Real.log_le_log_iff (minorWeightAxis_pos hA hx') (minorWeightAxis_pos hA hu)).mp
    simpa only [f,minorWeightAxis_log hA hx',minorWeightAxis_log hA hu] using H
  · have hx₀ : x=0 := h0.symm
    have hu := hx.trans hxu
    rw [hx₀,minorWeightAxis,Real.zero_rpow (by linarith only [hp] : p-2≠0),zero_div]
    exact div_nonneg (Real.rpow_nonneg hu _) (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg hu _) hA.le) _)

private theorem minorWeightAxis_decreasing_from_endpoint {p A l x : ℝ} (hp : 2<p) (hA : 0<A)
    (hl : 0≤l) (hlx : l≤x) (hSignal : minorWeightSignal p A l≤0) :
    minorWeightAxis p A x≤minorWeightAxis p A l := by
  have hl' : 0<l := by
    by_contra! bad
    have eq := le_antisymm bad hl
    rw [eq,minorWeightSignal,Real.zero_rpow (by linarith only [hp] : p≠0),mul_zero,sub_zero] at hSignal
    exact (not_lt_of_ge hSignal) (mul_pos (by linarith only [hp]) hA)
  have hx := hl'.trans_le hlx
  let f := logMinorWeightAxis p A
  let f' (z : ℝ) := minorWeightSignal p A z/(z*(z^p+A))
  have hD (z : ℝ) (hz : z∈Icc l x) : HasDerivAt f (f' z) z :=
    hasDerivAt_logMinorWeightAxis hp hA (hl'.trans_le hz.1)
  have anti : AntitoneOn f (Icc l x) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc l x)
    · intro z hz
      exact (hD z hz).continuousAt.continuousWithinAt
    · intro z hz
      exact (hD z (interior_subset hz)).hasDerivWithinAt
    · intro z hz
      have hz' : z∈Icc l x := interior_subset hz
      have hz₀ := hl'.trans_le hz'.1
      have sign := (minorWeightSignal_anti hp hl'.le hz'.1).trans hSignal
      exact div_nonpos_of_nonpos_of_nonneg sign (mul_nonneg hz₀.le (add_nonneg (Real.rpow_nonneg hz₀.le _) hA.le))
  have H := anti (left_mem_Icc.mpr hlx) (right_mem_Icc.mpr hlx) hlx
  apply (Real.log_le_log_iff (minorWeightAxis_pos hA hx) (minorWeightAxis_pos hA hl')).mp
  simpa only [f,minorWeightAxis_log hA hx,minorWeightAxis_log hA hl'] using H

private theorem minorWeightAxis_min_endpoints {p A l x u : ℝ} (hp : 2<p) (hA : 0<A)
    (hl : 0≤l) (hlx : l≤x) (hxu : x≤u) :
    min (minorWeightAxis p A l) (minorWeightAxis p A u)≤minorWeightAxis p A x := by
  rcases le_total 0 (minorWeightSignal p A x) with h | h
  · exact (min_le_left _ _).trans (minorWeightAxis_increasing_to_endpoint hp hA hl hlx h)
  · exact (min_le_right _ _).trans
      (minorWeightAxis_decreasing_from_endpoint hp hA (hl.trans hlx) hxu h)


end HlawkaSchatten.MiddlePrimal

end

section

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private noncomputable def minorWeight (p x y z : ℝ) : ℝ :=
  ((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p)

private theorem minorWeight_factor {p x y z : ℝ} (hx : 0≤x) (hy : 0≤y) :
    minorWeight p x y z=y^(p-2)*minorWeightAxis p (y^p+z^p) x := by
  simp only [minorWeight,minorWeightAxis,Real.mul_rpow hx hy,add_assoc]
  ring

private theorem minorWeight_swap (p x y z : ℝ) : minorWeight p x y z=minorWeight p y x z := by
  simp only [minorWeight,mul_comm x y,add_comm (x^p) (y^p)]

/-- Increasing the magnitude of the unused coordinate decreases this Hessian weight. -/
private theorem minorWeight_unused_anti {p x y z u : ℝ} (hp : 2<p) (hx : 0≤x) (hy : 0≤y)
    (hz : 0≤z) (hzu : z≤u) (hBase : 0<x^p+y^p+z^p) :
    minorWeight p x y u≤minorWeight p x y z := by
  have hp₀ : 0<p := by linarith only [hp]
  have hexp : 0≤2-1/p := by
    have h := (div_le_iff₀ hp₀).mpr (show (1:ℝ)≤2*p by linarith only [hp])
    linarith only [h]
  unfold minorWeight
  have hMass := add_le_add (le_refl (x^p+y^p)) (Real.rpow_le_rpow hz hzu hp₀.le)
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg (mul_nonneg hx hy) _)
    (Real.rpow_pos_of_pos hBase _) (Real.rpow_le_rpow hBase.le hMass hexp)

private theorem minorWeight_x_corner {p l x u y z lower : ℝ} (hp : 2<p)
    (hl : 0≤l) (hlx : l≤x) (hxu : x≤u) (hy : 0≤y) (hz : 0<z)
    (hL : lower≤minorWeight p l y z) (hU : lower≤minorWeight p u y z) :
    lower≤minorWeight p x y z := by
  have hA : 0<y^p+z^p := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hy _) (Real.rpow_pos_of_pos hz _)
  have H := mul_le_mul_of_nonneg_left (minorWeightAxis_min_endpoints hp hA hl hlx hxu)
    (Real.rpow_nonneg hy (p-2))
  rw [mul_min_of_nonneg _ _ (Real.rpow_nonneg hy _),←minorWeight_factor (hl.trans hlx) hy,
    ←minorWeight_factor hl hy,←minorWeight_factor ((hl.trans hlx).trans hxu) hy] at H
  exact (le_min hL hU).trans H

/-- The correlated lower bound evaluates the four corners with the largest unused magnitude. -/
private theorem minorWeight_lower_corners {p x y z lx ux ly uy uz lower : ℝ}
    (hp : 2<p) (hX₀ : 0≤lx) (hXl : lx≤x) (hXu : x≤ux)
    (hY₀ : 0≤ly) (hYl : ly≤y) (hYu : y≤uy) (hZ₀ : 0≤z) (hZu : z≤uz) (hUZ : 0<uz)
    (hBase : 0<x^p+y^p+z^p)
    (hLL : lower≤minorWeight p lx ly uz) (hLU : lower≤minorWeight p lx uy uz)
    (hUL : lower≤minorWeight p ux ly uz) (hUU : lower≤minorWeight p ux uy uz) :
    lower≤minorWeight p x y z := by
  have left : lower≤minorWeight p lx y uz := by
    rw [minorWeight_swap]
    exact minorWeight_x_corner hp hY₀ hYl hYu hX₀ hUZ
      (by rwa [minorWeight_swap]) (by rwa [minorWeight_swap])
  have right : lower≤minorWeight p ux y uz := by
    rw [minorWeight_swap]
    exact minorWeight_x_corner hp hY₀ hYl hYu (hX₀.trans (hXl.trans hXu)) hUZ
      (by rwa [minorWeight_swap]) (by rwa [minorWeight_swap])
  exact (minorWeight_x_corner hp hX₀ hXl hXu (hY₀.trans hYl) hUZ left right).trans
    (minorWeight_unused_anti hp (hX₀.trans hXl) (hY₀.trans hYl) hZ₀ hZu hBase)

private theorem minorWeight_upper_active_increasing {p x y z u : ℝ}
    (hp : 2<p) (hx : 0≤x) (hy : 0≤y) (hA : 0<y^p+z^p) (hxu : x≤u)
    (hSignal : 0≤minorWeightSignal p (y^p+z^p) u) :
    minorWeight p x y z≤minorWeight p u y z := by
  rw [minorWeight_factor hx hy,minorWeight_factor (hx.trans hxu) hy]
  exact mul_le_mul_of_nonneg_left (minorWeightAxis_increasing_to_endpoint hp hA hx hxu hSignal)
    (Real.rpow_nonneg hy _)

private theorem minorWeight_upper_active_decreasing {p x y z l : ℝ}
    (hp : 2<p) (hl : 0≤l) (hy : 0≤y) (hA : 0<y^p+z^p) (hlx : l≤x)
    (hSignal : minorWeightSignal p (y^p+z^p) l≤0) :
    minorWeight p x y z≤minorWeight p l y z := by
  rw [minorWeight_factor (hl.trans hlx) hy,minorWeight_factor hl hy]
  exact mul_le_mul_of_nonneg_left (minorWeightAxis_decreasing_from_endpoint hp hA hl hlx hSignal)
    (Real.rpow_nonneg hy _)

end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private structure EndpointPowers where
  lower : ℕ × ℕ
  upper : ℕ × ℕ

private def EndpointPowers.range (e : EndpointPowers) (a : RatInterval) : RatInterval :=
  ⟨(powerIntervalFromScaled a.lo e.lower).values.lo,(powerIntervalFromScaled a.hi e.upper).values.hi⟩

private def EndpointPowers.Valid (e : EndpointPowers) (a ex : RatInterval) : Prop :=
  0≤a.lo ∧ 0<ex.lo ∧ (powerIntervalFromScaled a.lo e.lower).Valid a.lo ex.lo ex.hi ∧
    (powerIntervalFromScaled a.hi e.upper).Valid a.hi ex.lo ex.hi

private instance endpointPowersValidDecidable (e : EndpointPowers) (a ex : RatInterval) : Decidable (e.Valid a ex) := by
  unfold EndpointPowers.Valid
  infer_instance

private theorem EndpointPowers.sound {e : EndpointPowers} {a ex : RatInterval} {x q : ℝ}
    (h : e.Valid a ex) (hx : a.Contains x) (hq : ex.Contains q) :
    (e.range a).Contains (x^q) :=
  RatInterval.contains_rpow_of_certificates hx hq h.1 h.2.1 h.2.2.1 h.2.2.2

private def weightExponent (p : RatInterval) : RatInterval := p.sub (RatInterval.point 2)
private def denExponent (p : RatInterval) : RatInterval := (RatInterval.point 2).sub p.reciprocal

end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private structure MinorBoxPowers where
  firstMoment : EndpointPowers
  secondMoment : EndpointPowers
  remainingMoment : EndpointPowers
  numerator : EndpointPowers
  denominator : EndpointPowers

private def MinorBoxPowers.mass (M : MinorBoxPowers) (x y z : RatInterval) : RatInterval :=
  ((M.firstMoment.range x).add (M.secondMoment.range y)).add (M.remainingMoment.range z)

private def MinorBoxPowers.range (M : MinorBoxPowers) (x y z : RatInterval) : RatInterval :=
  (M.numerator.range (x.mulNonneg y)).divPos (M.denominator.range (M.mass x y z))

private def MinorBoxPowers.Valid (M : MinorBoxPowers) (x y z p : RatInterval) : Prop :=
  2<p.lo ∧ M.firstMoment.Valid x p ∧ M.secondMoment.Valid y p ∧ M.remainingMoment.Valid z p ∧
  M.numerator.Valid (x.mulNonneg y) (weightExponent p) ∧
  M.denominator.Valid (M.mass x y z) (denExponent p) ∧ 0<(M.denominator.range (M.mass x y z)).lo

private instance instMinorBoxPowersValid (M : MinorBoxPowers) (x y z p : RatInterval) :
    Decidable (M.Valid x y z p) := by
  unfold MinorBoxPowers.Valid
  infer_instance

private theorem MinorBoxPowers.sound {M : MinorBoxPowers} {X Y Z P : RatInterval} {p x y z : ℝ}
    (checked : M.Valid X Y Z P) (hP : P.Contains p)
    (hX : X.Contains x) (hY : Y.Contains y) (hZ : Z.Contains z) :
    (M.range X Y Z).Contains (minorWeight p x y z) := by
  obtain ⟨hP0,hM1,hM2,hM3,hN,hD,hD0⟩ := checked
  have hP' : (0:ℚ)<P.lo := (by norm_num : (0:ℚ)<2).trans hP0
  have hProd := RatInterval.contains_mulNonneg hX hY hM1.1 hM2.1
  have hWeight := RatInterval.contains_sub hP (RatInterval.point_contains (2:ℚ))
  have hNum := EndpointPowers.sound hN hProd hWeight
  have hMass := RatInterval.contains_add (RatInterval.contains_add
    (EndpointPowers.sound hM1 hX hP) (EndpointPowers.sound hM2 hY hP))
    (EndpointPowers.sound hM3 hZ hP)
  have hExp := RatInterval.contains_sub (RatInterval.point_contains (2:ℚ))
    (RatInterval.contains_reciprocal hP hP')
  have hDen := EndpointPowers.sound hD hMass hExp
  simpa only [MinorBoxPowers.range,minorWeight,Rat.cast_ofNat] using
    (RatInterval.contains_divPos hNum hDen hD0)

private theorem minorWeight_upper_active_increasing' {p x y z u : ℝ}
    (hp : 2<p) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hxu : x≤u)
    (hSignal : 0≤minorWeightSignal p (y^p+z^p) u) :
    minorWeight p x y z≤minorWeight p u y z := by
  rcases lt_or_eq_of_le hy with hy' | eq
  · exact minorWeight_upper_active_increasing hp hx hy
      (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hy' _) (Real.rpow_nonneg hz _)) hxu hSignal
  · subst y
    simp [minorWeight,Real.zero_rpow (show p-2≠0 by linarith only [hp])]

private theorem minorWeight_upper_active_decreasing' {p x y z l : ℝ}
    (hp : 2<p) (hl : 0≤l) (hy : 0≤y) (hz : 0≤z) (hlx : l≤x)
    (hSignal : minorWeightSignal p (y^p+z^p) l≤0) :
    minorWeight p x y z≤minorWeight p l y z := by
  rcases lt_or_eq_of_le hy with hy' | eq
  · exact minorWeight_upper_active_decreasing hp hl hy
      (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hy' _) (Real.rpow_nonneg hz _)) hlx hSignal
  · subst y
    simp [minorWeight,Real.zero_rpow (show p-2≠0 by linarith only [hp])]


end HlawkaSchatten.MiddlePrimal

end

section

namespace HlawkaSchatten.Threshold

private theorem RatInterval.contains_log_of_witnesses {a out : RatInterval} {x : ℝ}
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

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell15Weight0Corner0 : MinorBoxPowers := ⟨⟨(5127542775627,5131874548706),(5127542775627,5131874548706)⟩,⟨(9533057955587,9533634289751),(9533057955587,9533634289751)⟩,⟨(10481723363694,10482347615555),(10481723363694,10482347615555)⟩,⟨(7684907860761,7691865102500),(7684907860761,7691865102500)⟩,⟨(47217203798500,47234623168052),(47234696722729,47252126705019)⟩⟩
private theorem minor310Cell15Weight0Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (158234817/1000000000 : ℝ)≤minorWeight p (48581/60000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (48581/60000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((158234817/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight0Corner0.range
    (RatInterval.point (48581/60000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight0Corner1 : MinorBoxPowers := ⟨⟨(5127542775627,5131874548706),(5127542775627,5131874548706)⟩,⟨(10481723363694,10482347615555),(10481723363694,10482347615555)⟩,⟨(10481723363694,10482347615555),(10481723363694,10482347615555)⟩,⟨(7958026219874,7964274877000),(7958026219874,7964274877000)⟩,⟨(50255117548165,50274402603227),(50273214347828,50292510650285)⟩⟩
private theorem minor310Cell15Weight0Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (158234817/1000000000 : ℝ)≤minorWeight p (48581/60000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (48581/60000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((158234817/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight0Corner1.range
    (RatInterval.point (48581/60000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight0Corner2 : MinorBoxPowers := ⟨⟨(6182740674916,6186500106513),(6182740674916,6186500106513)⟩,⟨(9533057955587,9533634289751),(9533057955587,9533634289751)⟩,⟨(10481723363694,10482347615555),(10481723363694,10482347615555)⟩,⟨(8232611534257,8238115411693),(8232611534257,8238115411693)⟩,⟨(50601058318704,50620558648091),(50617188351731,50636698732374)⟩⟩
private theorem minor310Cell15Weight0Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (158234817/1000000000 : ℝ)≤minorWeight p (51541/60000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (51541/60000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((158234817/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight0Corner2.range
    (RatInterval.point (51541/60000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight0Corner3 : MinorBoxPowers := ⟨⟨(6182740674916,6186500106513),(6182740674916,6186500106513)⟩,⟨(10481723363694,10482347615555),(10481723363694,10482347615555)⟩,⟨(10481723363694,10482347615555),(10481723363694,10482347615555)⟩,⟨(8525195049141,8529870809337),(8525195049141,8529870809337)⟩,⟨(53723964315650,53745432989170),(53740650992313,53762130301561)⟩⟩
private theorem minor310Cell15Weight0Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (158234817/1000000000 : ℝ)≤minorWeight p (51541/60000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (51541/60000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((158234817/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight0Corner3.range
    (RatInterval.point (51541/60000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight0 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(48581/60000:ℚ), (51541/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (158234817/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight0Corner0Sound p hp) (minor310Cell15Weight0Corner1Sound p hp) (minor310Cell15Weight0Corner2Sound p hp) (minor310Cell15Weight0Corner3Sound p hp)


private def minor310Cell15Weight1Corner0 : MinorBoxPowers := ⟨⟨(9533057955587,9533634289751),(9533057955587,9533634289751)⟩,⟨(9533057955587,9533634289751),(9533057955587,9533634289751)⟩,⟨(6182740674916,6186500106513),(6182740674916,6186500106513)⟩,⟨(9654272313579,9655439673554),(9654272313579,9655439673554)⟩,⟨(47554514146545,47572138429018),(47570090674220,47587724433063)⟩⟩
private theorem minor310Cell15Weight1Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (481354191/2500000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (51541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (51541/60000:ℚ))
  have h0 : (((481354191/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (51541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight1Corner1 : MinorBoxPowers := ⟨⟨(9533057955587,9533634289751),(9533057955587,9533634289751)⟩,⟨(10481723363694,10482347615555),(10481723363694,10482347615555)⟩,⟨(6182740674916,6186500106513),(6182740674916,6186500106513)⟩,⟨(9997381048322,9997390046984),(9997381048322,9997390046984)⟩,⟨(50601058318704,50620558648091),(50617188351731,50636698732374)⟩⟩
private theorem minor310Cell15Weight1Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (481354191/2500000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (51541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (51541/60000:ℚ))
  have h0 : (((481354191/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (51541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight1Corner2 : MinorBoxPowers := ⟨⟨(10481723363694,10482347615555),(10481723363694,10482347615555)⟩,⟨(9533057955587,9533634289751),(9533057955587,9533634289751)⟩,⟨(6182740674916,6186500106513),(6182740674916,6186500106513)⟩,⟨(9997381048322,9997390046984),(9997381048322,9997390046984)⟩,⟨(50601058318704,50620558648091),(50617188351731,50636698732374)⟩⟩
private theorem minor310Cell15Weight1Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (481354191/2500000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (51541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (51541/60000:ℚ))
  have h0 : (((481354191/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (51541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight1Corner3 : MinorBoxPowers := ⟨⟨(10481723363694,10482347615555),(10481723363694,10482347615555)⟩,⟨(10481723363694,10482347615555),(10481723363694,10482347615555)⟩,⟨(6182740674916,6186500106513),(6182740674916,6186500106513)⟩,⟨(10351450698332,10352683721672),(10351450698332,10352683721672)⟩,⟨(53723964315650,53745432989170),(53740650992313,53762130301561)⟩⟩
private theorem minor310Cell15Weight1Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (481354191/2500000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (51541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (51541/60000:ℚ))
  have h0 : (((481354191/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (51541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight1 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(48581/60000:ℚ), (51541/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (481354191/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(48581/60000:ℚ), (51541/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight1Corner0Sound p hp) (minor310Cell15Weight1Corner1Sound p hp) (minor310Cell15Weight1Corner2Sound p hp) (minor310Cell15Weight1Corner3Sound p hp)


private theorem minor310Cell15Weight2First (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(7559/60000:ℚ), (12319/60000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (12319/60000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (12319/60000 : ℝ)
  have h2 : (⟨(12319/60000:ℚ), (12319/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12319/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(14236086967/10000000000000:ℚ), (16795792321/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7559/60000:ℚ) (14236086967,14354543315)) (right:=powerIntervalFromScaled (12319/60000:ℚ) (66759055562,67183169284)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(85214455768173/10000000000000:ℚ), (17089176498767/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (85214455768173,85445882493835)) (right:=powerIntervalFromScaled (197/100:ℚ) (85214455768173,85445882493835)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(4261434592757/500000000000:ℚ), (85513065663119/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(49432641275981/5000000000000:ℚ), (99537208431871/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(33379527781/5000000000000:ℚ), (16795792321/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12319/60000:ℚ) (66759055562,67183169284)) (right:=powerIntervalFromScaled (12319/60000:ℚ) (66759055562,67183169284)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(277717671137/10000000000000:ℚ), (279750716899/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(98585531835063/10000000000000:ℚ), (49629745380367/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (98585531835063/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell15Weight2Second (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((12319/60000 : ℝ)^p+(197/100 : ℝ)^p) (12319/60000 : ℝ) := by
  let v0 : ℝ := (12319/60000 : ℝ)
  have h0 : (⟨(12319/60000:ℚ), (12319/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12319/60000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(33379527781/5000000000000:ℚ), (16795792321/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12319/60000:ℚ) (66759055562,67183169284)) (right:=powerIntervalFromScaled (12319/60000:ℚ) (66759055562,67183169284)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(85214455768173/10000000000000:ℚ), (17089176498767/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (85214455768173,85445882493835)) (right:=powerIntervalFromScaled (197/100:ℚ) (85214455768173,85445882493835)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(17056242964747/2000000000000:ℚ), (85513065663119/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(24731552298883/2500000000000:ℚ), (99537208431871/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(277717671137/10000000000000:ℚ), (279750716899/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(98646458478633/10000000000000:ℚ), (49629745380367/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (98646458478633/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell15Weight2Data : MinorBoxPowers := ⟨⟨(66759055562,67183169284),(66759055562,67183169284)⟩,⟨(66759055562,67183169284),(66759055562,67183169284)⟩,⟨(85214455768173,85445882493835),(85214455768173,85445882493835)⟩,⟨(250797699703,253994408018),(250797699703,253994408018)⟩,⟨(369577083479005,369894247010143),(371271976915493,371590999005857)⟩⟩

private theorem minor310Cell15Weight2 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(7559/60000:ℚ), (12319/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(7559/60000:ℚ), (12319/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(687257/1000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(7559/60000:ℚ), (12319/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(7559/60000:ℚ), (12319/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell15Weight2First p hp y hy)
  have boundY : minorWeight p (12319/60000 : ℝ) y (197/100 : ℝ)≤minorWeight p (12319/60000 : ℝ) (12319/60000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (12319/60000 : ℝ) y,minorWeight_swap p (12319/60000 : ℝ) (12319/60000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(12319/60000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell15Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell15Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (12319/60000:ℚ)) (RatInterval.point_contains (12319/60000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell15Weight2Data.range (RatInterval.point (12319/60000:ℚ)) (RatInterval.point (12319/60000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((687257/1000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell15Weight3First (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(7559/60000 : ℝ)^p) (12319/60000 : ℝ) := by
  let v0 : ℝ := (7559/60000 : ℝ)
  have h0 : (⟨(7559/60000:ℚ), (7559/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7559/60000:ℚ)
  let v2 : ℝ := (12319/60000 : ℝ)
  have h2 : (⟨(12319/60000:ℚ), (12319/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12319/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(85214455768173/10000000000000:ℚ), (117443092079/12500000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (85214455768173,85445882493835)) (right:=powerIntervalFromScaled (203/100:ℚ) (93688757592700,93954473663200)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(14236086967/10000000000000:ℚ), (2870908663/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7559/60000:ℚ) (14236086967,14354543315)) (right:=powerIntervalFromScaled (7559/60000:ℚ) (14236086967,14354543315)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(4261434592757/500000000000:ℚ), (18793765641303/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(49432641275981/5000000000000:ℚ), (854529031503/78125000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(33379527781/5000000000000:ℚ), (16795792321/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12319/60000:ℚ) (66759055562,67183169284)) (right:=powerIntervalFromScaled (12319/60000:ℚ) (66759055562,67183169284)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(277717671137/10000000000000:ℚ), (279750716899/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(98585531835063/10000000000000:ℚ), (109101998361247/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (98585531835063/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell15Weight3Second (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((12319/60000 : ℝ)^p+(7559/60000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (12319/60000 : ℝ)
  have h0 : (⟨(12319/60000:ℚ), (12319/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12319/60000:ℚ)
  let v2 : ℝ := (7559/60000 : ℝ)
  have h2 : (⟨(7559/60000:ℚ), (7559/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7559/60000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(33379527781/5000000000000:ℚ), (16795792321/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12319/60000:ℚ) (66759055562,67183169284)) (right:=powerIntervalFromScaled (12319/60000:ℚ) (66759055562,67183169284)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(14236086967/10000000000000:ℚ), (2870908663/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7559/60000:ℚ) (14236086967,14354543315)) (right:=powerIntervalFromScaled (7559/60000:ℚ) (14236086967,14354543315)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(80995142529/10000000000000:ℚ), (81537712599/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(93954365333/10000000000000:ℚ), (47454948733/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(85214455768173/10000000000000:ℚ), (17089176498767/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (85214455768173,85445882493835)) (right:=powerIntervalFromScaled (197/100:ℚ) (85214455768173,85445882493835)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(354492135995599/10000000000000:ℚ), (355796654704329/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-88925675084749/2500000000000:ℚ), (-354397226098133/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-354397226098133/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell15Weight3Data : MinorBoxPowers := ⟨⟨(66759055562,67183169284),(66759055562,67183169284)⟩,⟨(85214455768173,85445882493835),(85214455768173,85445882493835)⟩,⟨(14236086967,14354543315),(14236086967,14354543315)⟩,⟨(3486747206946,3499394460157),(3486747206946,3499394460157)⟩,⟨(369194263783529,369511007784042),(370886213667852,371204812582004)⟩⟩

private theorem minor310Cell15Weight3 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(7559/60000:ℚ), (12319/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(7559/60000:ℚ), (12319/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(7559/60000 : ℝ)^p) : minorWeight p x y z≤(47392319/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(7559/60000:ℚ), (12319/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(7559/60000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell15Weight3First p hp y hy)
  have boundY : minorWeight p (12319/60000 : ℝ) y (7559/60000 : ℝ)≤minorWeight p (12319/60000 : ℝ) (197/100 : ℝ) (7559/60000 : ℝ) := by
    rw [minorWeight_swap p (12319/60000 : ℝ) y,minorWeight_swap p (12319/60000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(12319/60000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell15Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell15Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (12319/60000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (7559/60000:ℚ))
  have exactUpper : ((minor310Cell15Weight3Data.range (RatInterval.point (12319/60000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (7559/60000:ℚ))).hi:ℝ)≤
      (((47392319/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell15Weight4Corner0 : MinorBoxPowers := ⟨⟨(13945556144608,13951428209162),(13945556144608,13951428209162)⟩,⟨(13945556144608,13951428209162),(13945556144608,13951428209162)⟩,⟨(18760881275435,18775829172603),(18760881275435,18775829172603)⟩,⟨(12765607925702,12776360635002),(12765607925702,12776360635002)⟩,⟨(133681905405986,133764300320228),(133810698751447,133893203687064)⟩⟩
private theorem minor310Cell15Weight4Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (86386313/1000000000 : ℝ)≤minorWeight p (66659/60000 : ℝ) (66659/60000 : ℝ) (73219/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (66659/60000:ℚ))
    (RatInterval.point_contains (66659/60000:ℚ)) (RatInterval.point_contains (73219/60000:ℚ))
  have h0 : (((86386313/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight4Corner0.range
    (RatInterval.point (66659/60000:ℚ)) (RatInterval.point (66659/60000:ℚ))
    (RatInterval.point (73219/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight4Corner1 : MinorBoxPowers := ⟨⟨(13945556144608,13951428209162),(13945556144608,13951428209162)⟩,⟨(18760881275435,18775829172603),(18760881275435,18775829172603)⟩,⟨(18760881275435,18775829172603),(18760881275435,18775829172603)⟩,⟨(14234063548972,14251402986269),(14234063548972,14251402986269)⟩,⟨(157722944666739,157826359657199),(157907524376983,158011104308931)⟩⟩
private theorem minor310Cell15Weight4Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (86386313/1000000000 : ℝ)≤minorWeight p (66659/60000 : ℝ) (73219/60000 : ℝ) (73219/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (66659/60000:ℚ))
    (RatInterval.point_contains (73219/60000:ℚ)) (RatInterval.point_contains (73219/60000:ℚ))
  have h0 : (((86386313/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight4Corner1.range
    (RatInterval.point (66659/60000:ℚ)) (RatInterval.point (73219/60000:ℚ))
    (RatInterval.point (73219/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight4Corner2 : MinorBoxPowers := ⟨⟨(18760881275435,18775829172603),(18760881275435,18775829172603)⟩,⟨(13945556144608,13951428209162),(13945556144608,13951428209162)⟩,⟨(18760881275435,18775829172603),(18760881275435,18775829172603)⟩,⟨(14234063548972,14251402986269),(14234063548972,14251402986269)⟩,⟨(157722944666739,157826359657199),(157907524376983,158011104308931)⟩⟩
private theorem minor310Cell15Weight4Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (86386313/1000000000 : ℝ)≤minorWeight p (73219/60000 : ℝ) (66659/60000 : ℝ) (73219/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (73219/60000:ℚ))
    (RatInterval.point_contains (66659/60000:ℚ)) (RatInterval.point_contains (73219/60000:ℚ))
  have h0 : (((86386313/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight4Corner2.range
    (RatInterval.point (73219/60000:ℚ)) (RatInterval.point (66659/60000:ℚ))
    (RatInterval.point (73219/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight4Corner3 : MinorBoxPowers := ⟨⟨(18760881275435,18775829172603),(18760881275435,18775829172603)⟩,⟨(18760881275435,18775829172603),(18760881275435,18775829172603)⟩,⟨(18760881275435,18775829172603),(18760881275435,18775829172603)⟩,⟨(15871438813992,15896740306516),(15871438813992,15896740306516)⟩,⟨(183353286175947,183480071501963),(183599299342386,183726313323050)⟩⟩
private theorem minor310Cell15Weight4Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (86386313/1000000000 : ℝ)≤minorWeight p (73219/60000 : ℝ) (73219/60000 : ℝ) (73219/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (73219/60000:ℚ))
    (RatInterval.point_contains (73219/60000:ℚ)) (RatInterval.point_contains (73219/60000:ℚ))
  have h0 : (((86386313/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight4Corner3.range
    (RatInterval.point (73219/60000:ℚ)) (RatInterval.point (73219/60000:ℚ))
    (RatInterval.point (73219/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight4 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(66659/60000:ℚ), (73219/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(66659/60000:ℚ), (73219/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(66659/60000:ℚ), (73219/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (86386313/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(66659/60000:ℚ), (73219/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight4Corner0Sound p hp) (minor310Cell15Weight4Corner1Sound p hp) (minor310Cell15Weight4Corner2Sound p hp) (minor310Cell15Weight4Corner3Sound p hp)


private def minor310Cell15Weight5Corner0 : MinorBoxPowers := ⟨⟨(4800972787184,4805428447876),(4800972787184,4805428447876)⟩,⟨(9081252834947,9082359333412),(9081252834947,9082359333412)⟩,⟨(10979071921739,10980370111349),(10979071921739,10980370111349)⟩,⟨(7368293440715,7376030383800),(7368293440715,7376030383800)⟩,⟨(46332083019464,46348967421383),(46353609336614,46370506701661)⟩⟩
private theorem minor310Cell15Weight5Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (301096527/2000000000 : ℝ)≤minorWeight p (47581/60000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47581/60000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((301096527/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight5Corner0.range
    (RatInterval.point (47581/60000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight5Corner1 : MinorBoxPowers := ⟨⟨(4800972787184,4805428447876),(4800972787184,4805428447876)⟩,⟨(10979071921739,10980370111349),(10979071921739,10980370111349)⟩,⟨(10979071921739,10980370111349),(10979071921739,10980370111349)⟩,⟨(7901456328429,7907854426911),(7901456328429,7907854426911)⟩,⟨(52440601871706,52461256279356),(52463870689579,52484539794863)⟩⟩
private theorem minor310Cell15Weight5Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (301096527/2000000000 : ℝ)≤minorWeight p (47581/60000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47581/60000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((301096527/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight5Corner1.range
    (RatInterval.point (47581/60000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight5Corner2 : MinorBoxPowers := ⟨⟨(6570314731747,6573804514913),(6570314731747,6573804514913)⟩,⟨(9081252834947,9082359333412),(9081252834947,9082359333412)⟩,⟨(10979071921739,10980370111349),(10979071921739,10980370111349)⟩,⟨(8269786630411,8275187239022),(8269786630411,8275187239022)⟩,⟨(52017414482771,52037802015645),(52036799644157,52057199384059)⟩⟩
private theorem minor310Cell15Weight5Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (301096527/2000000000 : ℝ)≤minorWeight p (52541/60000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (52541/60000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((301096527/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight5Corner2.range
    (RatInterval.point (52541/60000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight5Corner3 : MinorBoxPowers := ⟨⟨(6570314731747,6573804514913),(6570314731747,6573804514913)⟩,⟨(10979071921739,10980370111349),(10979071921739,10980370111349)⟩,⟨(10979071921739,10980370111349),(10979071921739,10980370111349)⟩,⟨(8868180730228,8871841984998),(8868180730228,8871841984998)⟩,⟨(58409192225882,58433694215708),(58430172088611,58454687867804)⟩⟩
private theorem minor310Cell15Weight5Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (301096527/2000000000 : ℝ)≤minorWeight p (52541/60000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (52541/60000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((301096527/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight5Corner3.range
    (RatInterval.point (52541/60000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight5 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47581/60000:ℚ), (52541/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (301096527/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight5Corner0Sound p hp) (minor310Cell15Weight5Corner1Sound p hp) (minor310Cell15Weight5Corner2Sound p hp) (minor310Cell15Weight5Corner3Sound p hp)


private def minor310Cell15Weight6Corner0 : MinorBoxPowers := ⟨⟨(9081252834947,9082359333412),(9081252834947,9082359333412)⟩,⟨(9081252834947,9082359333412),(9081252834947,9082359333412)⟩,⟨(6570314731747,6573804514913),(6570314731747,6573804514913)⟩,⟨(9315466263896,9317736474241),(9315466263896,9317736474241)⟩,⟨(45929699388345,45946341914138),(45947529963652,45964183189856)⟩⟩
private theorem minor310Cell15Weight6Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1832158389/10000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (52541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (52541/60000:ℚ))
  have h0 : (((1832158389/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (52541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight6Corner1 : MinorBoxPowers := ⟨⟨(9081252834947,9082359333412),(9081252834947,9082359333412)⟩,⟨(10979071921739,10980370111349),(10979071921739,10980370111349)⟩,⟨(6570314731747,6573804514913),(6570314731747,6573804514913)⟩,⟨(9989524773321,9989560751871),(9989524773321,9989560751871)⟩,⟨(52017414482771,52037802015645),(52036799644157,52057199384059)⟩⟩
private theorem minor310Cell15Weight6Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1832158389/10000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (52541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (52541/60000:ℚ))
  have h0 : (((1832158389/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (52541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight6Corner2 : MinorBoxPowers := ⟨⟨(10979071921739,10980370111349),(10979071921739,10980370111349)⟩,⟨(9081252834947,9082359333412),(9081252834947,9082359333412)⟩,⟨(6570314731747,6573804514913),(6570314731747,6573804514913)⟩,⟨(9989524773321,9989560751871),(9989524773321,9989560751871)⟩,⟨(52017414482771,52037802015645),(52036799644157,52057199384059)⟩⟩
private theorem minor310Cell15Weight6Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1832158389/10000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (52541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (52541/60000:ℚ))
  have h0 : (((1832158389/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (52541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight6Corner3 : MinorBoxPowers := ⟨⟨(10979071921739,10980370111349),(10979071921739,10980370111349)⟩,⟨(10979071921739,10980370111349),(10979071921739,10980370111349)⟩,⟨(6570314731747,6573804514913),(6570314731747,6573804514913)⟩,⟨(10709824675893,10712357532074),(10709824675893,10712357532074)⟩,⟨(58409192225882,58433694215708),(58430172088611,58454687867804)⟩⟩
private theorem minor310Cell15Weight6Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1832158389/10000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (52541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (52541/60000:ℚ))
  have h0 : (((1832158389/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (52541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight6 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47581/60000:ℚ), (52541/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1832158389/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47581/60000:ℚ), (52541/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight6Corner0Sound p hp) (minor310Cell15Weight6Corner1Sound p hp) (minor310Cell15Weight6Corner2Sound p hp) (minor310Cell15Weight6Corner3Sound p hp)


private theorem minor310Cell15Weight7First (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(5659/60000:ℚ), (14219/60000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (14219/60000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (14219/60000 : ℝ)
  have h2 : (⟨(14219/60000:ℚ), (14219/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14219/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(284818267/500000000000:ℚ), (21141619671/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5659/60000:ℚ) (5696365340,5750418885)) (right:=powerIntervalFromScaled (14219/60000:ℚ) (105101068514,105708098355)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(81180826132557/10000000000000:ℚ), (40698150910587/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (81180826132557,81396301821174)) (right:=powerIntervalFromScaled (97/50:ℚ) (81180826132557,81396301821174)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(81186522497897/10000000000000:ℚ), (81502009919529/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(2354409152439/250000000000:ℚ), (23717084886583/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(52550534257/5000000000000:ℚ), (21141619671/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14219/60000:ℚ) (105101068514,105708098355)) (right:=powerIntervalFromScaled (14219/60000:ℚ) (105101068514,105708098355)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(218610222509/5000000000000:ℚ), (440168521551/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(93736197576009/10000000000000:ℚ), (47215559550657/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (93736197576009/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell15Weight7Second (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((14219/60000 : ℝ)^p+(97/50 : ℝ)^p) (14219/60000 : ℝ) := by
  let v0 : ℝ := (14219/60000 : ℝ)
  have h0 : (⟨(14219/60000:ℚ), (14219/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14219/60000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(52550534257/5000000000000:ℚ), (21141619671/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14219/60000:ℚ) (105101068514,105708098355)) (right:=powerIntervalFromScaled (14219/60000:ℚ) (105101068514,105708098355)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(81180826132557/10000000000000:ℚ), (40698150910587/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (81180826132557,81396301821174)) (right:=powerIntervalFromScaled (97/50:ℚ) (81180826132557,81396301821174)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(81285927201071/10000000000000:ℚ), (81502009919529/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(47145837776621/5000000000000:ℚ), (23717084886583/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(218610222509/5000000000000:ℚ), (440168521551/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(93851507031691/10000000000000:ℚ), (47215559550657/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (93851507031691/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell15Weight7Data : MinorBoxPowers := ⟨⟨(105101068514,105708098355),(105101068514,105708098355)⟩,⟨(105101068514,105708098355),(105101068514,105708098355)⟩,⟨(81180826132557,81396301821174),(81180826132557,81396301821174)⟩,⟨(350221696394,354278914135),(350221696394,354278914135)⟩,⟨(341189721297190,341476037994994),(342720375883597,343008341922287)⟩⟩

private theorem minor310Cell15Weight7 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(5659/60000:ℚ), (14219/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(5659/60000:ℚ), (14219/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(5191817/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(5659/60000:ℚ), (14219/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(5659/60000:ℚ), (14219/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell15Weight7First p hp y hy)
  have boundY : minorWeight p (14219/60000 : ℝ) y (97/50 : ℝ)≤minorWeight p (14219/60000 : ℝ) (14219/60000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (14219/60000 : ℝ) y,minorWeight_swap p (14219/60000 : ℝ) (14219/60000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(14219/60000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell15Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell15Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (14219/60000:ℚ)) (RatInterval.point_contains (14219/60000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell15Weight7Data.range (RatInterval.point (14219/60000:ℚ)) (RatInterval.point (14219/60000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((5191817/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell15Weight8First (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(5659/60000 : ℝ)^p) (14219/60000 : ℝ) := by
  let v0 : ℝ := (5659/60000 : ℝ)
  have h0 : (⟨(5659/60000:ℚ), (5659/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5659/60000:ℚ)
  let v2 : ℝ := (14219/60000 : ℝ)
  have h2 : (⟨(14219/60000:ℚ), (14219/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14219/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(81180826132557/10000000000000:ℚ), (98418305924913/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (81180826132557,81396301821174)) (right:=powerIntervalFromScaled (103/50:ℚ) (98134206769041,98418305924913)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(284818267/500000000000:ℚ), (1150083777/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5659/60000:ℚ) (5696365340,5750418885)) (right:=powerIntervalFromScaled (5659/60000:ℚ) (5696365340,5750418885)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(81186522497897/10000000000000:ℚ), (49212028171899/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(2354409152439/250000000000:ℚ), (114565601584181/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(52550534257/5000000000000:ℚ), (21141619671/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14219/60000:ℚ) (105101068514,105708098355)) (right:=powerIntervalFromScaled (14219/60000:ℚ) (105101068514,105708098355)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(218610222509/5000000000000:ℚ), (440168521551/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(93736197576009/10000000000000:ℚ), (114128381139163/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (93736197576009/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell15Weight8Second (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((14219/60000 : ℝ)^p+(5659/60000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (14219/60000 : ℝ)
  have h0 : (⟨(14219/60000:ℚ), (14219/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14219/60000:ℚ)
  let v2 : ℝ := (5659/60000 : ℝ)
  have h2 : (⟨(5659/60000:ℚ), (5659/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5659/60000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(52550534257/5000000000000:ℚ), (21141619671/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14219/60000:ℚ) (105101068514,105708098355)) (right:=powerIntervalFromScaled (14219/60000:ℚ) (105101068514,105708098355)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(284818267/500000000000:ℚ), (1150083777/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5659/60000:ℚ) (5696365340,5750418885)) (right:=powerIntervalFromScaled (5659/60000:ℚ) (5696365340,5750418885)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(55398716927/5000000000000:ℚ), (2786462931/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(12852502327/1000000000000:ℚ), (32434428517/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(81180826132557/10000000000000:ℚ), (40698150910587/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (81180826132557,81396301821174)) (right:=powerIntervalFromScaled (97/50:ℚ) (81180826132557,81396301821174)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(337712236711437/10000000000000:ℚ), (338934200783369/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-338805675760099/10000000000000:ℚ), (-337582498997369/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-337582498997369/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell15Weight8Data : MinorBoxPowers := ⟨⟨(105101068514,105708098355),(105101068514,105708098355)⟩,⟨(81180826132557,81396301821174),(81180826132557,81396301821174)⟩,⟨(5696365340,5750418885),(5696365340,5750418885)⟩,⟨(4047368406627,4059968454454),(4047368406627,4059968454454)⟩,⟨(340488476673675,340774038297837),(342013948476723,342301153109407)⟩⟩

private theorem minor310Cell15Weight8 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(5659/60000:ℚ), (14219/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(5659/60000:ℚ), (14219/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(5659/60000 : ℝ)^p) : minorWeight p x y z≤(59619763/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(5659/60000:ℚ), (14219/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(5659/60000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell15Weight8First p hp y hy)
  have boundY : minorWeight p (14219/60000 : ℝ) y (5659/60000 : ℝ)≤minorWeight p (14219/60000 : ℝ) (97/50 : ℝ) (5659/60000 : ℝ) := by
    rw [minorWeight_swap p (14219/60000 : ℝ) y,minorWeight_swap p (14219/60000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(14219/60000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell15Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell15Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (14219/60000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (5659/60000:ℚ))
  have exactUpper : ((minor310Cell15Weight8Data.range (RatInterval.point (14219/60000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (5659/60000:ℚ))).hi:ℝ)≤
      (((59619763/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell15Weight9Corner0 : MinorBoxPowers := ⟨⟨(12177101532748,12180138050694),(12177101532748,12180138050694)⟩,⟨(12177101532748,12180138050694),(12177101532748,12180138050694)⟩,⟨(21123021941280,21143025508793),(21123021941280,21143025508793)⟩,⟨(11555916690606,11561680644095),(11555916690606,11561680644095)⟩,⟨(128063470932108,128141095439769),(128187120322513,128264849194653)⟩⟩
private theorem minor310Cell15Weight9Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (30865937/400000000 : ℝ)≤minorWeight p (63859/60000 : ℝ) (63859/60000 : ℝ) (76019/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (63859/60000:ℚ))
    (RatInterval.point_contains (63859/60000:ℚ)) (RatInterval.point_contains (76019/60000:ℚ))
  have h0 : (((30865937/400000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight9Corner0.range
    (RatInterval.point (63859/60000:ℚ)) (RatInterval.point (63859/60000:ℚ))
    (RatInterval.point (76019/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight9Corner1 : MinorBoxPowers := ⟨⟨(12177101532748,12180138050694),(12177101532748,12180138050694)⟩,⟨(21123021941280,21143025508793),(21123021941280,21143025508793)⟩,⟨(21123021941280,21143025508793),(21123021941280,21143025508793)⟩,⟨(14145439559143,14162366023354),(14145439559143,14162366023354)⟩,⟨(173270390173278,173387872839237),(173501166764650,173618860818756)⟩⟩
private theorem minor310Cell15Weight9Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (30865937/400000000 : ℝ)≤minorWeight p (63859/60000 : ℝ) (76019/60000 : ℝ) (76019/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (63859/60000:ℚ))
    (RatInterval.point_contains (76019/60000:ℚ)) (RatInterval.point_contains (76019/60000:ℚ))
  have h0 : (((30865937/400000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight9Corner1.range
    (RatInterval.point (63859/60000:ℚ)) (RatInterval.point (76019/60000:ℚ))
    (RatInterval.point (76019/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight9Corner2 : MinorBoxPowers := ⟨⟨(21123021941280,21143025508793),(21123021941280,21143025508793)⟩,⟨(12177101532748,12180138050694),(12177101532748,12180138050694)⟩,⟨(21123021941280,21143025508793),(21123021941280,21143025508793)⟩,⟨(14145439559143,14162366023354),(14145439559143,14162366023354)⟩,⟨(173270390173278,173387872839237),(173501166764650,173618860818756)⟩⟩
private theorem minor310Cell15Weight9Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (30865937/400000000 : ℝ)≤minorWeight p (76019/60000 : ℝ) (63859/60000 : ℝ) (76019/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (76019/60000:ℚ))
    (RatInterval.point_contains (63859/60000:ℚ)) (RatInterval.point_contains (76019/60000:ℚ))
  have h0 : (((30865937/400000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight9Corner2.range
    (RatInterval.point (76019/60000:ℚ)) (RatInterval.point (63859/60000:ℚ))
    (RatInterval.point (76019/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight9Corner3 : MinorBoxPowers := ⟨⟨(21123021941280,21143025508793),(21123021941280,21143025508793)⟩,⟨(21123021941280,21143025508793),(21123021941280,21143025508793)⟩,⟨(21123021941280,21143025508793),(21123021941280,21143025508793)⟩,⟨(17315239083027,17348049782181),(17315239083027,17348049782181)⟩,⟨(223870035931722,224035466753519),(224227072296053,224392851928164)⟩⟩
private theorem minor310Cell15Weight9Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (30865937/400000000 : ℝ)≤minorWeight p (76019/60000 : ℝ) (76019/60000 : ℝ) (76019/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (76019/60000:ℚ))
    (RatInterval.point_contains (76019/60000:ℚ)) (RatInterval.point_contains (76019/60000:ℚ))
  have h0 : (((30865937/400000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight9Corner3.range
    (RatInterval.point (76019/60000:ℚ)) (RatInterval.point (76019/60000:ℚ))
    (RatInterval.point (76019/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight9 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(63859/60000:ℚ), (76019/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(63859/60000:ℚ), (76019/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(63859/60000:ℚ), (76019/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (30865937/400000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(63859/60000:ℚ), (76019/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight9Corner0Sound p hp) (minor310Cell15Weight9Corner1Sound p hp) (minor310Cell15Weight9Corner2Sound p hp) (minor310Cell15Weight9Corner3Sound p hp)


private def minor310Cell15Weight10Corner0 : MinorBoxPowers := ⟨⟨(4488922540648,4493470358655),(4488922540648,4493470358655)⟩,⟨(8644316660854,8645908881015),(8644316660854,8645908881015)⟩,⟨(11492313848437,11494337450027),(11492313848437,11494337450027)⟩,⟨(7059125796474,7067579096109),(7059125796474,7067579096109)⟩,⟨(45594836092150,45611277967584),(45620286060661,45636743165258)⟩⟩
private theorem minor310Cell15Weight10Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (35717539/250000000 : ℝ)≤minorWeight p (15527/20000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (15527/20000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((35717539/250000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight10Corner0.range
    (RatInterval.point (15527/20000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight10Corner1 : MinorBoxPowers := ⟨⟨(4488922540648,4493470358655),(4488922540648,4493470358655)⟩,⟨(11492313848437,11494337450027),(11492313848437,11494337450027)⟩,⟨(11492313848437,11494337450027),(11492313848437,11494337450027)⟩,⟨(7839319389397,7845880035629),(7839319389397,7845880035629)⟩,⟨(54819173677371,54841343009948),(54848049584322,54870237461090)⟩⟩
private theorem minor310Cell15Weight10Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (35717539/250000000 : ℝ)≤minorWeight p (15527/20000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (15527/20000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((35717539/250000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight10Corner1.range
    (RatInterval.point (15527/20000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight10Corner2 : MinorBoxPowers := ⟨⟨(6974184965796,6977363040393),(6974184965796,6977363040393)⟩,⟨(8644316660854,8645908881015),(8644316660854,8645908881015)⟩,⟨(11492313848437,11494337450027),(11492313848437,11494337450027)⟩,⟨(8301315689461,8306628264475),(8301315689461,8306628264475)⟩,⟨(53606163307994,53627556932775),(53628781235301,53650189264754)⟩⟩
private theorem minor310Cell15Weight10Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (35717539/250000000 : ℝ)≤minorWeight p (17847/20000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (17847/20000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((35717539/250000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight10Corner2.range
    (RatInterval.point (17847/20000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight10Corner3 : MinorBoxPowers := ⟨⟨(6974184965796,6977363040393),(6974184965796,6977363040393)⟩,⟨(11492313848437,11494337450027),(11492313848437,11494337450027)⟩,⟨(11492313848437,11494337450027),(11492313848437,11494337450027)⟩,⟨(9218799454516,9221376652086),(9218799454516,9221376652086)⟩,⟨(63423509731389,63451357028096),(63449263486813,63477128215140)⟩⟩
private theorem minor310Cell15Weight10Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (35717539/250000000 : ℝ)≤minorWeight p (17847/20000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (17847/20000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((35717539/250000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight10Corner3.range
    (RatInterval.point (17847/20000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight10 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(15527/20000:ℚ), (17847/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (35717539/250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight10Corner0Sound p hp) (minor310Cell15Weight10Corner1Sound p hp) (minor310Cell15Weight10Corner2Sound p hp) (minor310Cell15Weight10Corner3Sound p hp)


private def minor310Cell15Weight11Corner0 : MinorBoxPowers := ⟨⟨(8644316660854,8645908881015),(8644316660854,8645908881015)⟩,⟨(8644316660854,8645908881015),(8644316660854,8645908881015)⟩,⟨(6974184965796,6977363040393),(6974184965796,6977363040393)⟩,⟨(8983547098567,8986856811222),(8983547098567,8986856811222)⟩,⟨(44469847631057,44485619719926),(44489481987887,44505265708972)⟩⟩
private theorem minor310Cell15Weight11Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1744747253/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (17847/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (17847/20000:ℚ))
  have h0 : (((1744747253/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (17847/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight11Corner1 : MinorBoxPowers := ⟨⟨(8644316660854,8645908881015),(8644316660854,8645908881015)⟩,⟨(11492313848437,11494337450027),(11492313848437,11494337450027)⟩,⟨(6974184965796,6977363040393),(6974184965796,6977363040393)⟩,⟨(9976432916174,9976513807541),(9976432916174,9976513807541)⟩,⟨(53606163307994,53627556932775),(53628781235301,53650189264754)⟩⟩
private theorem minor310Cell15Weight11Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1744747253/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (17847/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (17847/20000:ℚ))
  have h0 : (((1744747253/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (17847/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight11Corner2 : MinorBoxPowers := ⟨⟨(11492313848437,11494337450027),(11492313848437,11494337450027)⟩,⟨(8644316660854,8645908881015),(8644316660854,8645908881015)⟩,⟨(6974184965796,6977363040393),(6974184965796,6977363040393)⟩,⟨(9976432916174,9976513807541),(9976432916174,9976513807541)⟩,⟨(53606163307994,53627556932775),(53628781235301,53650189264754)⟩⟩
private theorem minor310Cell15Weight11Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1744747253/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (17847/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (17847/20000:ℚ))
  have h0 : (((1744747253/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (17847/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight11Corner3 : MinorBoxPowers := ⟨⟨(11492313848437,11494337450027),(11492313848437,11494337450027)⟩,⟨(11492313848437,11494337450027),(11492313848437,11494337450027)⟩,⟨(6974184965796,6977363040393),(6974184965796,6977363040393)⟩,⟨(11075154510946,11079055148141),(11075154510946,11079055148141)⟩,⟨(63423509731389,63451357028096),(63449263486813,63477128215140)⟩⟩
private theorem minor310Cell15Weight11Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1744747253/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (17847/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (17847/20000:ℚ))
  have h0 : (((1744747253/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (17847/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight11 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(15527/20000:ℚ), (17847/20000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1744747253/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(15527/20000:ℚ), (17847/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight11Corner0Sound p hp) (minor310Cell15Weight11Corner1Sound p hp) (minor310Cell15Weight11Corner2Sound p hp) (minor310Cell15Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell15Weight12First (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(1253/20000:ℚ), (5373/20000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (5373/20000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (5373/20000 : ℝ)
  have h2 : (⟨(5373/20000:ℚ), (5373/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5373/20000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1561199063/10000000000000:ℚ), (1227497059/78125000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1253/20000:ℚ) (1561199063,1578594548)) (right:=powerIntervalFromScaled (5373/20000:ℚ) (156295753040,157119623552)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(77279702317607/10000000000000:ℚ), (77479993207211/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (77279702317607,77479993207211)) (right:=powerIntervalFromScaled (191/100:ℚ) (77279702317607,77479993207211)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(7728126351667/1000000000000:ℚ), (77637112830763/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(89646265679337/10000000000000:ℚ), (90369599335009/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1953696913/125000000000:ℚ), (1227497059/78125000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5373/20000:ℚ) (156295753040,157119623552)) (right:=powerIntervalFromScaled (5373/20000:ℚ) (156295753040,157119623552)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(325095166323/5000000000000:ℚ), (654246112471/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(44496009783433/5000000000000:ℚ), (89719409002363/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (44496009783433/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell15Weight12Second (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((5373/20000 : ℝ)^p+(191/100 : ℝ)^p) (5373/20000 : ℝ) := by
  let v0 : ℝ := (5373/20000 : ℝ)
  have h0 : (⟨(5373/20000:ℚ), (5373/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5373/20000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1953696913/125000000000:ℚ), (1227497059/78125000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5373/20000:ℚ) (156295753040,157119623552)) (right:=powerIntervalFromScaled (5373/20000:ℚ) (156295753040,157119623552)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(77279702317607/10000000000000:ℚ), (77479993207211/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (77279702317607,77479993207211)) (right:=powerIntervalFromScaled (191/100:ℚ) (77279702317607,77479993207211)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(77435998070647/10000000000000:ℚ), (77637112830763/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(1796515155239/200000000000:ℚ), (90369599335009/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(325095166323/5000000000000:ℚ), (654246112471/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(89171511649479/10000000000000:ℚ), (89719409002363/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (89171511649479/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell15Weight12Data : MinorBoxPowers := ⟨⟨(156295753040,157119623552),(156295753040,157119623552)⟩,⟨(156295753040,157119623552),(156295753040,157119623552)⟩,⟨(77279702317607,77479993207211),(77279702317607,77479993207211)⟩,⟨(468972065897,473929213809),(468972065897,473929213809)⟩,⟨(314810362992368,315068518042371),(316190939266863,316450555498162)⟩⟩

private theorem minor310Cell15Weight12 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1253/20000:ℚ), (5373/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(1253/20000:ℚ), (5373/20000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(3010887/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(1253/20000:ℚ), (5373/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(1253/20000:ℚ), (5373/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell15Weight12First p hp y hy)
  have boundY : minorWeight p (5373/20000 : ℝ) y (191/100 : ℝ)≤minorWeight p (5373/20000 : ℝ) (5373/20000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (5373/20000 : ℝ) y,minorWeight_swap p (5373/20000 : ℝ) (5373/20000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(5373/20000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell15Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell15Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (5373/20000:ℚ)) (RatInterval.point_contains (5373/20000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell15Weight12Data.range (RatInterval.point (5373/20000:ℚ)) (RatInterval.point (5373/20000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((3010887/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell15Weight13First (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(1253/20000 : ℝ)^p) (5373/20000 : ℝ) := by
  let v0 : ℝ := (1253/20000 : ℝ)
  have h0 : (⟨(1253/20000:ℚ), (1253/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1253/20000:ℚ)
  let v2 : ℝ := (5373/20000 : ℝ)
  have h2 : (⟨(5373/20000:ℚ), (5373/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5373/20000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(77279702317607/10000000000000:ℚ), (51512526813269/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (77279702317607,77479993207211)) (right:=powerIntervalFromScaled (209/100:ℚ) (102721715596393,103025053626538)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1561199063/10000000000000:ℚ), (394648637/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1253/20000:ℚ) (1561199063,1578594548)) (right:=powerIntervalFromScaled (1253/20000:ℚ) (1561199063,1578594548)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(7728126351667/1000000000000:ℚ), (51513316110543/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(89646265679337/10000000000000:ℚ), (23984599981069/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1953696913/125000000000:ℚ), (1227497059/78125000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5373/20000:ℚ) (156295753040,157119623552)) (right:=powerIntervalFromScaled (5373/20000:ℚ) (156295753040,157119623552)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(325095166323/5000000000000:ℚ), (654246112471/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(44496009783433/5000000000000:ℚ), (119272809572699/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (44496009783433/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell15Weight13Second (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((5373/20000 : ℝ)^p+(1253/20000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (5373/20000 : ℝ)
  have h0 : (⟨(5373/20000:ℚ), (5373/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5373/20000:ℚ)
  let v2 : ℝ := (1253/20000 : ℝ)
  have h2 : (⟨(1253/20000:ℚ), (1253/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1253/20000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1953696913/125000000000:ℚ), (1227497059/78125000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5373/20000:ℚ) (156295753040,157119623552)) (right:=powerIntervalFromScaled (5373/20000:ℚ) (156295753040,157119623552)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(1561199063/10000000000000:ℚ), (394648637/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1253/20000:ℚ) (1561199063,1578594548)) (right:=powerIntervalFromScaled (1253/20000:ℚ) (1561199063,1578594548)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(157856952103/10000000000000:ℚ), (1586982181/100000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(183114064439/10000000000000:ℚ), (184724725869/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(77279702317607/10000000000000:ℚ), (77479993207211/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (77279702317607,77479993207211)) (right:=powerIntervalFromScaled (191/100:ℚ) (77279702317607,77479993207211)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(64296712328249/2000000000000:ℚ), (322626691714827/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-80610894412597/2500000000000:ℚ), (-20081177307211/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-20081177307211/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell15Weight13Data : MinorBoxPowers := ⟨⟨(156295753040,157119623552),(156295753040,157119623552)⟩,⟨(77279702317607,77479993207211),(77279702317607,77479993207211)⟩,⟨(1561199063,1578594548),(1561199063,1578594548)⟩,⟨(4599348594638,4611640516354),(4599348594638,4611640516354)⟩,⟨(313754163086604,314011201242500),(315127348386815,315385838802269)⟩⟩

private theorem minor310Cell15Weight13 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1253/20000:ℚ), (5373/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1253/20000:ℚ), (5373/20000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(1253/20000 : ℝ)^p) : minorWeight p x y z≤(146982609/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(1253/20000:ℚ), (5373/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(1253/20000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell15Weight13First p hp y hy)
  have boundY : minorWeight p (5373/20000 : ℝ) y (1253/20000 : ℝ)≤minorWeight p (5373/20000 : ℝ) (191/100 : ℝ) (1253/20000 : ℝ) := by
    rw [minorWeight_swap p (5373/20000 : ℝ) y,minorWeight_swap p (5373/20000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(5373/20000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell15Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell15Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (5373/20000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (1253/20000:ℚ))
  have exactUpper : ((minor310Cell15Weight13Data.range (RatInterval.point (5373/20000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (1253/20000:ℚ))).hi:ℝ)≤
      (((146982609/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell15Weight14Corner0 : MinorBoxPowers := ⟨⟨(10568444248351,10569183898251),(10568444248351,10569183898251)⟩,⟨(10568444248351,10569183898251),(10568444248351,10569183898251)⟩,⟨(23680766617787,23706622076972),(23680766617787,23706622076972)⟩,⟨(10414258986113,10415716755103),(10414258986113,10415716755103)⟩,⟨(124952074965696,125027082764877),(125080403919729,125155519283354)⟩⟩
private theorem minor310Cell15Weight14Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (86512231/1250000000 : ℝ)≤minorWeight p (20353/20000 : ℝ) (20353/20000 : ℝ) (26273/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (20353/20000:ℚ))
    (RatInterval.point_contains (20353/20000:ℚ)) (RatInterval.point_contains (26273/20000:ℚ))
  have h0 : (((86512231/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight14Corner0.range
    (RatInterval.point (20353/20000:ℚ)) (RatInterval.point (20353/20000:ℚ))
    (RatInterval.point (26273/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight14Corner1 : MinorBoxPowers := ⟨⟨(10568444248351,10569183898251),(10568444248351,10569183898251)⟩,⟨(23680766617787,23706622076972),(23680766617787,23706622076972)⟩,⟨(23680766617787,23706622076972),(23680766617787,23706622076972)⟩,⟨(14003951700828,14020222846932),(14003951700828,14020222846932)⟩,⟨(192478225239725,192613543333759),(192771711213303,192907305481978)⟩⟩
private theorem minor310Cell15Weight14Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (86512231/1250000000 : ℝ)≤minorWeight p (20353/20000 : ℝ) (26273/20000 : ℝ) (26273/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (20353/20000:ℚ))
    (RatInterval.point_contains (26273/20000:ℚ)) (RatInterval.point_contains (26273/20000:ℚ))
  have h0 : (((86512231/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight14Corner1.range
    (RatInterval.point (20353/20000:ℚ)) (RatInterval.point (26273/20000:ℚ))
    (RatInterval.point (26273/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight14Corner2 : MinorBoxPowers := ⟨⟨(23680766617787,23706622076972),(23680766617787,23706622076972)⟩,⟨(10568444248351,10569183898251),(10568444248351,10569183898251)⟩,⟨(23680766617787,23706622076972),(23680766617787,23706622076972)⟩,⟨(14003951700828,14020222846932),(14003951700828,14020222846932)⟩,⟨(192478225239725,192613543333759),(192771711213303,192907305481978)⟩⟩
private theorem minor310Cell15Weight14Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (86512231/1250000000 : ℝ)≤minorWeight p (26273/20000 : ℝ) (20353/20000 : ℝ) (26273/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (26273/20000:ℚ))
    (RatInterval.point_contains (20353/20000:ℚ)) (RatInterval.point_contains (26273/20000:ℚ))
  have h0 : (((86512231/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight14Corner2.range
    (RatInterval.point (26273/20000:ℚ)) (RatInterval.point (20353/20000:ℚ))
    (RatInterval.point (26273/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight14Corner3 : MinorBoxPowers := ⟨⟨(23680766617787,23706622076972),(23680766617787,23706622076972)⟩,⟨(23680766617787,23706622076972),(23680766617787,23706622076972)⟩,⟨(23680766617787,23706622076972),(23680766617787,23706622076972)⟩,⟨(18830976212579,18872119250105),(18830976212579,18872119250105)⟩,⟨(271372987559671,271585939897444),(271871998048963,272085460756104)⟩⟩
private theorem minor310Cell15Weight14Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (86512231/1250000000 : ℝ)≤minorWeight p (26273/20000 : ℝ) (26273/20000 : ℝ) (26273/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (26273/20000:ℚ))
    (RatInterval.point_contains (26273/20000:ℚ)) (RatInterval.point_contains (26273/20000:ℚ))
  have h0 : (((86512231/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight14Corner3.range
    (RatInterval.point (26273/20000:ℚ)) (RatInterval.point (26273/20000:ℚ))
    (RatInterval.point (26273/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight14 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(20353/20000:ℚ), (26273/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(20353/20000:ℚ), (26273/20000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(20353/20000:ℚ), (26273/20000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (86512231/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(20353/20000:ℚ), (26273/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight14Corner0Sound p hp) (minor310Cell15Weight14Corner1Sound p hp) (minor310Cell15Weight14Corner2Sound p hp) (minor310Cell15Weight14Corner3Sound p hp)


private def minor310Cell15Weight15Corner0 : MinorBoxPowers := ⟨⟨(4191037451731,4195647672453),(4191037451731,4195647672453)⟩,⟨(8221982134881,8224017340588),(8221982134881,8224017340588)⟩,⟨(12021717943730,12024520239808),(12021717943730,12024520239808)⟩,⟨(6757361705332,6766469436310),(6757361705332,6766469436310)⟩,⟨(45001616747640,45017704603883),(45030914176030,45047019472834)⟩⟩
private theorem minor310Cell15Weight15Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (2705141/20000000 : ℝ)≤minorWeight p (45581/60000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (45581/60000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((2705141/20000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight15Corner0.range
    (RatInterval.point (45581/60000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight15Corner1 : MinorBoxPowers := ⟨⟨(4191037451731,4195647672453),(4191037451731,4195647672453)⟩,⟨(12021717943730,12024520239808),(12021717943730,12024520239808)⟩,⟨(12021717943730,12024520239808),(12021717943730,12024520239808)⟩,⟨(7771634577454,7778370363069),(7771634577454,7778370363069)⟩,⟨(57399430224540,57423270662025),(57434395467434,57458258742456)⟩⟩
private theorem minor310Cell15Weight15Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (2705141/20000000 : ℝ)≤minorWeight p (45581/60000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (45581/60000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((2705141/20000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight15Corner1.range
    (RatInterval.point (45581/60000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight15Corner2 : MinorBoxPowers := ⟨⟨(7394712961585,7397535081361),(7394712961585,7397535081361)⟩,⟨(8221982134881,8224017340588),(8221982134881,8224017340588)⟩,⟨(12021717943730,12024520239808),(12021717943730,12024520239808)⟩,⟨(8327189546646,8332429571563),(8327189546646,8332429571563)⟩,⟨(55374124053337,55396650407601),(55399962521408,55422505530912)⟩⟩
private theorem minor310Cell15Weight15Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (2705141/20000000 : ℝ)≤minorWeight p (54541/60000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (54541/60000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((2705141/20000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight15Corner2.range
    (RatInterval.point (54541/60000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight15Corner3 : MinorBoxPowers := ⟨⟨(7394712961585,7397535081361),(7394712961585,7397535081361)⟩,⟨(12021717943730,12024520239808),(12021717943730,12024520239808)⟩,⟨(12021717943730,12024520239808),(12021717943730,12024520239808)⟩,⟨(9577091923711,9578514148606),(9577091923711,9578514148606)⟩,⟨(68784540632309,68816068746384),(68815583108390,68847132832959)⟩⟩
private theorem minor310Cell15Weight15Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (2705141/20000000 : ℝ)≤minorWeight p (54541/60000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (54541/60000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((2705141/20000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight15Corner3.range
    (RatInterval.point (54541/60000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight15 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(45581/60000:ℚ), (54541/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (2705141/20000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight15Corner0Sound p hp) (minor310Cell15Weight15Corner1Sound p hp) (minor310Cell15Weight15Corner2Sound p hp) (minor310Cell15Weight15Corner3Sound p hp)


private def minor310Cell15Weight16Corner0 : MinorBoxPowers := ⟨⟨(8221982134881,8224017340588),(8221982134881,8224017340588)⟩,⟨(8221982134881,8224017340588),(8221982134881,8224017340588)⟩,⟨(7394712961585,7397535081361),(7394712961585,7397535081361)⟩,⟨(8658479702146,8662766738527),(8658479702146,8662766738527)⟩,⟨(43168923654221,43183929658890),(43189938938494,43204957245248)⟩⟩
private theorem minor310Cell15Weight16Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1662737719/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (54541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (54541/60000:ℚ))
  have h0 : (((1662737719/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (54541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight16Corner1 : MinorBoxPowers := ⟨⟨(8221982134881,8224017340588),(8221982134881,8224017340588)⟩,⟨(12021717943730,12024520239808),(12021717943730,12024520239808)⟩,⟨(7394712961585,7397535081361),(7394712961585,7397535081361)⟩,⟨(9958108382489,9958252039025),(9958108382489,9958252039025)⟩,⟨(55374124053337,55396650407601),(55399962521408,55422505530912)⟩⟩
private theorem minor310Cell15Weight16Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1662737719/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (54541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (54541/60000:ℚ))
  have h0 : (((1662737719/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (54541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight16Corner2 : MinorBoxPowers := ⟨⟨(12021717943730,12024520239808),(12021717943730,12024520239808)⟩,⟨(8221982134881,8224017340588),(8221982134881,8224017340588)⟩,⟨(7394712961585,7397535081361),(7394712961585,7397535081361)⟩,⟨(9958108382489,9958252039025),(9958108382489,9958252039025)⟩,⟨(55374124053337,55396650407601),(55399962521408,55422505530912)⟩⟩
private theorem minor310Cell15Weight16Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1662737719/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (54541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (54541/60000:ℚ))
  have h0 : (((1662737719/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (54541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight16Corner3 : MinorBoxPowers := ⟨⟨(12021717943730,12024520239808),(12021717943730,12024520239808)⟩,⟨(12021717943730,12024520239808),(12021717943730,12024520239808)⟩,⟨(7394712961585,7397535081361),(7394712961585,7397535081361)⟩,⟨(11447472460696,11452809958411),(11447472460696,11452809958411)⟩,⟨(68784540632309,68816068746384),(68815583108390,68847132832959)⟩⟩
private theorem minor310Cell15Weight16Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1662737719/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (54541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (54541/60000:ℚ))
  have h0 : (((1662737719/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (54541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight16 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(45581/60000:ℚ), (54541/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1662737719/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(45581/60000:ℚ), (54541/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight16Corner0Sound p hp) (minor310Cell15Weight16Corner1Sound p hp) (minor310Cell15Weight16Corner2Sound p hp) (minor310Cell15Weight16Corner3Sound p hp)


private theorem minor310Cell15Weight17First (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(1859/60000:ℚ), (18019/60000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (18019/60000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (18019/60000 : ℝ)
  have h2 : (⟨(18019/60000:ℚ), (18019/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18019/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(84120033/5000000000000:ℚ), (223434902283/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1859/60000:ℚ) (168240066,170594460)) (right:=powerIntervalFromScaled (18019/60000:ℚ) (222362389350,223434902283)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(73508710383357/10000000000000:ℚ), (18423640206439/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (73508710383357,73694560825756)) (right:=powerIntervalFromScaled (47/25:ℚ) (73508710383357,73694560825756)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(73508878623423/10000000000000:ℚ), (73917995728039/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8527029920317/1000000000000:ℚ), (43020273513719/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(4447247787/200000000000:ℚ), (223434902283/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18019/60000:ℚ) (222362389350,223434902283)) (right:=powerIntervalFromScaled (18019/60000:ℚ) (222362389350,223434902283)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(57814221231/625000000000:ℚ), (930382933107/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(84339916270063/10000000000000:ℚ), (42557759743871/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (84339916270063/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell15Weight17Second (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((18019/60000 : ℝ)^p+(47/25 : ℝ)^p) (18019/60000 : ℝ) := by
  let v0 : ℝ := (18019/60000 : ℝ)
  have h0 : (⟨(18019/60000:ℚ), (18019/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18019/60000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(4447247787/200000000000:ℚ), (223434902283/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18019/60000:ℚ) (222362389350,223434902283)) (right:=powerIntervalFromScaled (18019/60000:ℚ) (222362389350,223434902283)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(73508710383357/10000000000000:ℚ), (18423640206439/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (73508710383357,73694560825756)) (right:=powerIntervalFromScaled (47/25:ℚ) (73508710383357,73694560825756)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(73731072772707/10000000000000:ℚ), (73917995728039/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(4276402220817/500000000000:ℚ), (43020273513719/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(57814221231/625000000000:ℚ), (930382933107/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(84597661483233/10000000000000:ℚ), (42557759743871/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (84597661483233/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell15Weight17Data : MinorBoxPowers := ⟨⟨(222362389350,223434902283),(222362389350,223434902283)⟩,⟨(222362389350,223434902283),(222362389350,223434902283)⟩,⟨(73508710383357,73694560825756),(73508710383357,73694560825756)⟩,⟨(607861901710,613739802114),(607861901710,613739802114)⟩,⟨(290355384098128,290587901146797),(291599098081393,291832907518573)⟩⟩

private theorem minor310Cell15Weight17 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1859/60000:ℚ), (18019/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(1859/60000:ℚ), (18019/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(21137539/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(1859/60000:ℚ), (18019/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(1859/60000:ℚ), (18019/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell15Weight17First p hp y hy)
  have boundY : minorWeight p (18019/60000 : ℝ) y (47/25 : ℝ)≤minorWeight p (18019/60000 : ℝ) (18019/60000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (18019/60000 : ℝ) y,minorWeight_swap p (18019/60000 : ℝ) (18019/60000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(18019/60000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell15Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell15Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (18019/60000:ℚ)) (RatInterval.point_contains (18019/60000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell15Weight17Data.range (RatInterval.point (18019/60000:ℚ)) (RatInterval.point (18019/60000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((21137539/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell15Weight18First (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(1859/60000 : ℝ)^p) (18019/60000 : ℝ) := by
  let v0 : ℝ := (1859/60000 : ℝ)
  have h0 : (⟨(1859/60000:ℚ), (1859/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1859/60000:ℚ)
  let v2 : ℝ := (18019/60000 : ℝ)
  have h2 : (⟨(18019/60000:ℚ), (18019/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18019/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(73508710383357/10000000000000:ℚ), (107777142260309/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (73508710383357,73694560825756)) (right:=powerIntervalFromScaled (53/25:ℚ) (107453686688508,107777142260309)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(84120033/5000000000000:ℚ), (8529723/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1859/60000:ℚ) (168240066,170594460)) (right:=powerIntervalFromScaled (1859/60000:ℚ) (168240066,170594460)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(73508878623423/10000000000000:ℚ), (107777312854769/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8527029920317/1000000000000:ℚ), (15681599020369/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(4447247787/200000000000:ℚ), (223434902283/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18019/60000:ℚ) (222362389350,223434902283)) (right:=powerIntervalFromScaled (18019/60000:ℚ) (222362389350,223434902283)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(57814221231/625000000000:ℚ), (930382933107/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(84339916270063/10000000000000:ℚ), (15565970577907/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (84339916270063/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell15Weight18Second (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((18019/60000 : ℝ)^p+(1859/60000 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (18019/60000 : ℝ)
  have h0 : (⟨(18019/60000:ℚ), (18019/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18019/60000:ℚ)
  let v2 : ℝ := (1859/60000 : ℝ)
  have h2 : (⟨(1859/60000:ℚ), (1859/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1859/60000:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(4447247787/200000000000:ℚ), (223434902283/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18019/60000:ℚ) (222362389350,223434902283)) (right:=powerIntervalFromScaled (18019/60000:ℚ) (222362389350,223434902283)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(84120033/5000000000000:ℚ), (8529723/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1859/60000:ℚ) (168240066,170594460)) (right:=powerIntervalFromScaled (1859/60000:ℚ) (168240066,170594460)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(27816328677/1250000000000:ℚ), (223605496743/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(129067765061/5000000000000:ℚ), (260276798209/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(73508710383357/10000000000000:ℚ), (18423640206439/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (73508710383357,73694560825756)) (right:=powerIntervalFromScaled (47/25:ℚ) (73508710383357,73694560825756)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(61159247038953/2000000000000:ℚ), (19179009454903/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-153303007874163/5000000000000:ℚ), (-76383989599139/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-76383989599139/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell15Weight18Data : MinorBoxPowers := ⟨⟨(222362389350,223434902283),(222362389350,223434902283)⟩,⟨(73508710383357,73694560825756),(73508710383357,73694560825756)⟩,⟨(168240066,170594460),(168240066,170594460)⟩,⟨(5140699273604,5152467364141),(5140699273604,5152467364141)⟩,⟨(288888207570465,289119201652261),(290122297955136,290354572936346)⟩⟩

private theorem minor310Cell15Weight18 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1859/60000:ℚ), (18019/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1859/60000:ℚ), (18019/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(1859/60000 : ℝ)^p) : minorWeight p x y z≤(178355061/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(1859/60000:ℚ), (18019/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(1859/60000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell15Weight18First p hp y hy)
  have boundY : minorWeight p (18019/60000 : ℝ) y (1859/60000 : ℝ)≤minorWeight p (18019/60000 : ℝ) (47/25 : ℝ) (1859/60000 : ℝ) := by
    rw [minorWeight_swap p (18019/60000 : ℝ) y,minorWeight_swap p (18019/60000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(18019/60000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell15Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell15Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (18019/60000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (1859/60000:ℚ))
  have exactUpper : ((minor310Cell15Weight18Data.range (RatInterval.point (18019/60000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (1859/60000:ℚ))).hi:ℝ)≤
      (((178355061/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell15Weight19Corner0 : MinorBoxPowers := ⟨⟨(9110412837722,9111485960886),(9110412837722,9111485960886)⟩,⟨(9110412837722,9111485960886),(9110412837722,9111485960886)⟩,⟨(26442496791026,26475064107680),(26442496791026,26475064107680)⟩,⟨(9337465564283,9339665429625),(9337465564283,9339665429625)⟩,⟨(124228530735586,124302932652524),(124391126565242,124465664549749)⟩⟩
private theorem minor310Cell15Weight19Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (623110643/10000000000 : ℝ)≤minorWeight p (58259/60000 : ℝ) (58259/60000 : ℝ) (81619/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (58259/60000:ℚ))
    (RatInterval.point_contains (58259/60000:ℚ)) (RatInterval.point_contains (81619/60000:ℚ))
  have h0 : (((623110643/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight19Corner0.range
    (RatInterval.point (58259/60000:ℚ)) (RatInterval.point (58259/60000:ℚ))
    (RatInterval.point (81619/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight19Corner1 : MinorBoxPowers := ⟨⟨(9110412837722,9111485960886),(9110412837722,9111485960886)⟩,⟨(26442496791026,26475064107680),(26442496791026,26475064107680)⟩,⟨(26442496791026,26475064107680),(26442496791026,26475064107680)⟩,⟨(13809822025629,13825202105518),(13809822025629,13825202105518)⟩,⟨(215760699790260,215918245017001),(216148765009205,216306685963840)⟩⟩
private theorem minor310Cell15Weight19Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (623110643/10000000000 : ℝ)≤minorWeight p (58259/60000 : ℝ) (81619/60000 : ℝ) (81619/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (58259/60000:ℚ))
    (RatInterval.point_contains (81619/60000:ℚ)) (RatInterval.point_contains (81619/60000:ℚ))
  have h0 : (((623110643/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight19Corner1.range
    (RatInterval.point (58259/60000:ℚ)) (RatInterval.point (81619/60000:ℚ))
    (RatInterval.point (81619/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight19Corner2 : MinorBoxPowers := ⟨⟨(26442496791026,26475064107680),(26442496791026,26475064107680)⟩,⟨(9110412837722,9111485960886),(9110412837722,9111485960886)⟩,⟨(26442496791026,26475064107680),(26442496791026,26475064107680)⟩,⟨(13809822025629,13825202105518),(13809822025629,13825202105518)⟩,⟨(215760699790260,215918245017001),(216148765009205,216306685963840)⟩⟩
private theorem minor310Cell15Weight19Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (623110643/10000000000 : ℝ)≤minorWeight p (81619/60000 : ℝ) (58259/60000 : ℝ) (81619/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (81619/60000:ℚ))
    (RatInterval.point_contains (58259/60000:ℚ)) (RatInterval.point_contains (81619/60000:ℚ))
  have h0 : (((623110643/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight19Corner2.range
    (RatInterval.point (81619/60000:ℚ)) (RatInterval.point (58259/60000:ℚ))
    (RatInterval.point (81619/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight19Corner3 : MinorBoxPowers := ⟨⟨(26442496791026,26475064107680),(26442496791026,26475064107680)⟩,⟨(26442496791026,26475064107680),(26442496791026,26475064107680)⟩,⟨(26442496791026,26475064107680),(26442496791026,26475064107680)⟩,⟨(20419487808918,20469817204948),(20419487808918,20469817204948)⟩,⟨(326753066601058,327023908629644),(327430874282673,327702439510614)⟩⟩
private theorem minor310Cell15Weight19Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (623110643/10000000000 : ℝ)≤minorWeight p (81619/60000 : ℝ) (81619/60000 : ℝ) (81619/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (81619/60000:ℚ))
    (RatInterval.point_contains (81619/60000:ℚ)) (RatInterval.point_contains (81619/60000:ℚ))
  have h0 : (((623110643/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight19Corner3.range
    (RatInterval.point (81619/60000:ℚ)) (RatInterval.point (81619/60000:ℚ))
    (RatInterval.point (81619/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight19 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(58259/60000:ℚ), (81619/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(58259/60000:ℚ), (81619/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(58259/60000:ℚ), (81619/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (623110643/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(58259/60000:ℚ), (81619/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight19Corner0Sound p hp) (minor310Cell15Weight19Corner1Sound p hp) (minor310Cell15Weight19Corner2Sound p hp) (minor310Cell15Weight19Corner3Sound p hp)


private def minor310Cell15Weight20Corner0 : MinorBoxPowers := ⟨⟨(3906964182519,3911608989933),(3906964182519,3911608989933)⟩,⟨(7813982646304,7816419786822),(7813982646304,7816419786822)⟩,⟨(12567553625649,12571189726728),(12567553625649,12571189726728)⟩,⟨(6462957433718,6472659101471),(6462957433718,6472659101471)⟩,⟨(44549122891478,44564941958960),(44582224129303,44598062822549)⟩⟩
private theorem minor310Cell15Weight20Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1277582747/10000000000 : ℝ)≤minorWeight p (44581/60000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (44581/60000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1277582747/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight20Corner0.range
    (RatInterval.point (44581/60000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight20Corner1 : MinorBoxPowers := ⟨⟨(3906964182519,3911608989933),(3906964182519,3911608989933)⟩,⟨(12567553625649,12571189726728),(12567553625649,12571189726728)⟩,⟨(12567553625649,12571189726728),(12567553625649,12571189726728)⟩,⟨(7698423013626,7705345964217),(7698423013626,7705345964217)⟩,⟨(60190432016128,60216111073482),(60232018538858,60257725228357)⟩⟩
private theorem minor310Cell15Weight20Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1277582747/10000000000 : ℝ)≤minorWeight p (44581/60000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (44581/60000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1277582747/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight20Corner1.range
    (RatInterval.point (44581/60000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight20Corner2 : MinorBoxPowers := ⟨⟨(7832261413004,7834681111958),(7832261413004,7834681111958)⟩,⟨(7813982646304,7816419786822),(7813982646304,7816419786822)⟩,⟨(12567553625649,12571189726728),(12567553625649,12571189726728)⟩,⟨(8347400715820,8352583877080),(8347400715820,8352583877080)⟩,⟨(57328684045991,57352478291127),(57357740173694,57381553387956)⟩⟩
private theorem minor310Cell15Weight20Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1277582747/10000000000 : ℝ)≤minorWeight p (55541/60000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (55541/60000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1277582747/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight20Corner2.range
    (RatInterval.point (55541/60000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight20Corner3 : MinorBoxPowers := ⟨⟨(7832261413004,7834681111958),(7832261413004,7834681111958)⟩,⟨(12567553625649,12571189726728),(12567553625649,12571189726728)⟩,⟨(12567553625649,12571189726728),(12567553625649,12571189726728)⟩,⟨(9943098408689,9943293391338),(9943098408689,9943293391338)⟩,⟨(74510563256384,74546132450625),(74547444938321,74583040509576)⟩⟩
private theorem minor310Cell15Weight20Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1277582747/10000000000 : ℝ)≤minorWeight p (55541/60000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (55541/60000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1277582747/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight20Corner3.range
    (RatInterval.point (55541/60000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight20 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(44581/60000:ℚ), (55541/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1277582747/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight20Corner0Sound p hp) (minor310Cell15Weight20Corner1Sound p hp) (minor310Cell15Weight20Corner2Sound p hp) (minor310Cell15Weight20Corner3Sound p hp)


private def minor310Cell15Weight21Corner0 : MinorBoxPowers := ⟨⟨(7813982646304,7816419786822),(7813982646304,7816419786822)⟩,⟨(7813982646304,7816419786822),(7813982646304,7816419786822)⟩,⟨(7832261413004,7834681111958),(7832261413004,7834681111958)⟩,⟨(8340228586534,8345431945631),(8340228586534,8345431945631)⟩,⟨(42021415102161,42035753094971),(42043412622618,42057763351683)⟩⟩
private theorem minor310Cell15Weight21Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (158572383/1000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (55541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (55541/60000:ℚ))
  have h0 : (((158572383/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (55541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight21Corner1 : MinorBoxPowers := ⟨⟨(7813982646304,7816419786822),(7813982646304,7816419786822)⟩,⟨(12567553625649,12571189726728),(12567553625649,12571189726728)⟩,⟨(7832261413004,7834681111958),(7832261413004,7834681111958)⟩,⟨(9934555247804,9934779408867),(9934555247804,9934779408867)⟩,⟨(57328684045991,57352478291127),(57357740173694,57381553387956)⟩⟩
private theorem minor310Cell15Weight21Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (158572383/1000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (55541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (55541/60000:ℚ))
  have h0 : (((158572383/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (55541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight21Corner2 : MinorBoxPowers := ⟨⟨(12567553625649,12571189726728),(12567553625649,12571189726728)⟩,⟨(7813982646304,7816419786822),(7813982646304,7816419786822)⟩,⟨(7832261413004,7834681111958),(7832261413004,7834681111958)⟩,⟨(9934555247804,9934779408867),(9934555247804,9934779408867)⟩,⟨(57328684045991,57352478291127),(57357740173694,57381553387956)⟩⟩
private theorem minor310Cell15Weight21Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (158572383/1000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (55541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (55541/60000:ℚ))
  have h0 : (((158572383/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (55541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight21Corner3 : MinorBoxPowers := ⟨⟨(12567553625649,12571189726728),(12567553625649,12571189726728)⟩,⟨(12567553625649,12571189726728),(12567553625649,12571189726728)⟩,⟨(7832261413004,7834681111958),(7832261413004,7834681111958)⟩,⟨(11826810468991,11833655030876),(11826810468991,11833655030876)⟩,⟨(74510563256384,74546132450625),(74547444938321,74583040509576)⟩⟩
private theorem minor310Cell15Weight21Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (158572383/1000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (55541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (55541/60000:ℚ))
  have h0 : (((158572383/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (55541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight21 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44581/60000:ℚ), (55541/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (158572383/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(44581/60000:ℚ), (55541/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight21Corner0Sound p hp) (minor310Cell15Weight21Corner1Sound p hp) (minor310Cell15Weight21Corner2Sound p hp) (minor310Cell15Weight21Corner3Sound p hp)


private theorem minor310Cell15Weight22First (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (19919/60000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (19919/60000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (19919/60000 : ℝ)
  have h2 : (⟨(19919/60000:ℚ), (19919/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19919/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (61341931169/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (19919/60000:ℚ) (305359836070,306709655845)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(69865482348699/10000000000000:ℚ), (8754701876821/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (69865482348699,70037615014568)) (right:=powerIntervalFromScaled (37/20:ℚ) (69865482348699,70037615014568)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(69865482348699/10000000000000:ℚ), (70344324670413/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8104395952449/1000000000000:ℚ), (81880793916361/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(30535983607/1000000000000:ℚ), (61341931169/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19919/60000:ℚ) (305359836070,306709655845)) (right:=powerIntervalFromScaled (19919/60000:ℚ) (305359836070,306709655845)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1270296918051/10000000000000:ℚ), (1277139006939/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(79766820517551/10000000000000:ℚ), (8061049699831/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (79766820517551/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell15Weight22Second (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((19919/60000 : ℝ)^p+(37/20 : ℝ)^p) (19919/60000 : ℝ) := by
  let v0 : ℝ := (19919/60000 : ℝ)
  have h0 : (⟨(19919/60000:ℚ), (19919/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19919/60000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(30535983607/1000000000000:ℚ), (61341931169/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19919/60000:ℚ) (305359836070,306709655845)) (right:=powerIntervalFromScaled (19919/60000:ℚ) (305359836070,306709655845)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(69865482348699/10000000000000:ℚ), (8754701876821/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (69865482348699,70037615014568)) (right:=powerIntervalFromScaled (37/20:ℚ) (69865482348699,70037615014568)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(70170842184769/10000000000000:ℚ), (70344324670413/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(20349544233583/2500000000000:ℚ), (81880793916361/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1270296918051/10000000000000:ℚ), (1277139006939/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(80121037927393/10000000000000:ℚ), (8061049699831/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (80121037927393/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell15Weight22Data : MinorBoxPowers := ⟨⟨(305359836070,306709655845),(305359836070,306709655845)⟩,⟨(305359836070,306709655845),(305359836070,306709655845)⟩,⟨(69865482348699,70037615014568),(69865482348699,70037615014568)⟩,⟨(767641954789,774443559581),(767641954789,774443559581)⟩,⟨(267742371910019,267951617585875),(268861523227847,269071910255306)⟩⟩

private theorem minor310Cell15Weight22 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (19919/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (19919/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(14462477/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (19919/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (19919/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell15Weight22First p hp y hy)
  have boundY : minorWeight p (19919/60000 : ℝ) y (37/20 : ℝ)≤minorWeight p (19919/60000 : ℝ) (19919/60000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (19919/60000 : ℝ) y,minorWeight_swap p (19919/60000 : ℝ) (19919/60000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(19919/60000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell15Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell15Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (19919/60000:ℚ)) (RatInterval.point_contains (19919/60000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell15Weight22Data.range (RatInterval.point (19919/60000:ℚ)) (RatInterval.point (19919/60000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((14462477/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell15Weight23First (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (19919/60000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (19919/60000 : ℝ)
  have h2 : (⟨(19919/60000:ℚ), (19919/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19919/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(69865482348699/10000000000000:ℚ), (56338501517651/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (69865482348699,70037615014568)) (right:=powerIntervalFromScaled (43/20:ℚ) (112332528183775,112677003035302)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(69865482348699/10000000000000:ℚ), (14084625379413/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8104395952449/1000000000000:ℚ), (65578015766547/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(30535983607/1000000000000:ℚ), (61341931169/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19919/60000:ℚ) (305359836070,306709655845)) (right:=powerIntervalFromScaled (19919/60000:ℚ) (305359836070,306709655845)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1270296918051/10000000000000:ℚ), (1277139006939/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(79766820517551/10000000000000:ℚ), (129885734615043/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (79766820517551/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell15Weight23Second (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((19919/60000 : ℝ)^p+(0 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (19919/60000 : ℝ)
  have h0 : (⟨(19919/60000:ℚ), (19919/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19919/60000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(30535983607/1000000000000:ℚ), (61341931169/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19919/60000:ℚ) (305359836070,306709655845)) (right:=powerIntervalFromScaled (19919/60000:ℚ) (305359836070,306709655845)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(30535983607/1000000000000:ℚ), (306709655847/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(354217409841/10000000000000:ℚ), (178505019703/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(69865482348699/10000000000000:ℚ), (8754701876821/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (69865482348699,70037615014568)) (right:=powerIntervalFromScaled (37/20:ℚ) (69865482348699,70037615014568)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(290640406570587/10000000000000:ℚ), (145818314460331/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-291282411510821/10000000000000:ℚ), (-290283396531181/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-290283396531181/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell15Weight23Data : MinorBoxPowers := ⟨⟨(305359836070,306709655845),(305359836070,306709655845)⟩,⟨(69865482348699,70037615014568),(69865482348699,70037615014568)⟩,⟨(0,2),(0,2)⟩,⟨(5669793519580,5680860059914),(5669793519580,5680860059914)⟩,⟨(265792225629310,265999485136127),(266899441955918,267107828715318)⟩⟩

private theorem minor310Cell15Weight23 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (19919/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (19919/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(213733117/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (19919/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell15Weight23First p hp y hy)
  have boundY : minorWeight p (19919/60000 : ℝ) y (0 : ℝ)≤minorWeight p (19919/60000 : ℝ) (37/20 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (19919/60000 : ℝ) y,minorWeight_swap p (19919/60000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(19919/60000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell15Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell15Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (19919/60000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell15Weight23Data.range (RatInterval.point (19919/60000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((213733117/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell15Weight24Corner0 : MinorBoxPowers := ⟨⟨(7795733077255,7798187577602),(7795733077255,7798187577602)⟩,⟨(7795733077255,7798187577602),(7795733077255,7798187577602)⟩,⟨(29416641740074,29456846195300),(29416641740074,29456846195300)⟩,⟨(8325892231845,8331135900991),(8325892231845,8331135900991)⟩,⟨(125847308252110,125923067081274),(126059746425289,126135683696051)⟩⟩
private theorem minor310Cell15Weight24Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (555207069/10000000000 : ℝ)≤minorWeight p (55459/60000 : ℝ) (55459/60000 : ℝ) (84419/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (55459/60000:ℚ))
    (RatInterval.point_contains (55459/60000:ℚ)) (RatInterval.point_contains (84419/60000:ℚ))
  have h0 : (((555207069/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight24Corner0.range
    (RatInterval.point (55459/60000:ℚ)) (RatInterval.point (55459/60000:ℚ))
    (RatInterval.point (84419/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight24Corner1 : MinorBoxPowers := ⟨⟨(7795733077255,7798187577602),(7795733077255,7798187577602)⟩,⟨(29416641740074,29456846195300),(29416641740074,29456846195300)⟩,⟨(29416641740074,29456846195300),(29416641740074,29456846195300)⟩,⟨(13563360184104,13577622627006),(13563360184104,13577622627006)⟩,⟨(243598062985466,243782964511375),(244108312164402,244293722464174)⟩⟩
private theorem minor310Cell15Weight24Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (555207069/10000000000 : ℝ)≤minorWeight p (55459/60000 : ℝ) (84419/60000 : ℝ) (84419/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (55459/60000:ℚ))
    (RatInterval.point_contains (84419/60000:ℚ)) (RatInterval.point_contains (84419/60000:ℚ))
  have h0 : (((555207069/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight24Corner1.range
    (RatInterval.point (55459/60000:ℚ)) (RatInterval.point (84419/60000:ℚ))
    (RatInterval.point (84419/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight24Corner2 : MinorBoxPowers := ⟨⟨(29416641740074,29456846195300),(29416641740074,29456846195300)⟩,⟨(7795733077255,7798187577602),(7795733077255,7798187577602)⟩,⟨(29416641740074,29456846195300),(29416641740074,29456846195300)⟩,⟨(13563360184104,13577622627006),(13563360184104,13577622627006)⟩,⟨(243598062985466,243782964511375),(244108312164402,244293722464174)⟩⟩
private theorem minor310Cell15Weight24Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (555207069/10000000000 : ℝ)≤minorWeight p (84419/60000 : ℝ) (55459/60000 : ℝ) (84419/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (84419/60000:ℚ))
    (RatInterval.point_contains (55459/60000:ℚ)) (RatInterval.point_contains (84419/60000:ℚ))
  have h0 : (((555207069/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight24Corner2.range
    (RatInterval.point (84419/60000:ℚ)) (RatInterval.point (55459/60000:ℚ))
    (RatInterval.point (84419/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight24Corner3 : MinorBoxPowers := ⟨⟨(29416641740074,29456846195300),(29416641740074,29456846195300)⟩,⟨(29416641740074,29456846195300),(29416641740074,29456846195300)⟩,⟨(29416641740074,29456846195300),(29416641740074,29456846195300)⟩,⟨(22081591474450,22141991640991),(22081591474450,22141991640991)⟩,⟨(390977711573100,391318475245472),(391877748703827,392219511133511)⟩⟩
private theorem minor310Cell15Weight24Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (555207069/10000000000 : ℝ)≤minorWeight p (84419/60000 : ℝ) (84419/60000 : ℝ) (84419/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (84419/60000:ℚ))
    (RatInterval.point_contains (84419/60000:ℚ)) (RatInterval.point_contains (84419/60000:ℚ))
  have h0 : (((555207069/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight24Corner3.range
    (RatInterval.point (84419/60000:ℚ)) (RatInterval.point (84419/60000:ℚ))
    (RatInterval.point (84419/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight24 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(55459/60000:ℚ), (84419/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(55459/60000:ℚ), (84419/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(55459/60000:ℚ), (84419/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (555207069/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(55459/60000:ℚ), (84419/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight24Corner0Sound p hp) (minor310Cell15Weight24Corner1Sound p hp) (minor310Cell15Weight24Corner2Sound p hp) (minor310Cell15Weight24Corner3Sound p hp)


private def minor310Cell15Weight25Corner0 : MinorBoxPowers := ⟨⟨(3636350664298,3641004143261),(3636350664298,3641004143261)⟩,⟨(7420052281263,7422851970004),(7420052281263,7422851970004)⟩,⟨(13130090922951,13134617787088),(13130090922951,13134617787088)⟩,⟨(6175868722430,6186105274339),(6175868722430,6186105274339)⟩,⟨(44234589238583,44250222111109),(44271482335629,44287137020360)⟩⟩
private theorem minor310Cell15Weight25Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (301039923/2500000000 : ℝ)≤minorWeight p (14527/20000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (14527/20000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((301039923/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight25Corner0.range
    (RatInterval.point (14527/20000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight25Corner1 : MinorBoxPowers := ⟨⟨(3636350664298,3641004143261),(3636350664298,3641004143261)⟩,⟨(13130090922951,13134617787088),(13130090922951,13134617787088)⟩,⟨(13130090922951,13134617787088),(13130090922951,13134617787088)⟩,⟨(7619707824656,7626829347192),(7619707824656,7626829347192)⟩,⟨(63201694610153,63229391872703),(63250486706261,63278216955575)⟩⟩
private theorem minor310Cell15Weight25Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (301039923/2500000000 : ℝ)≤minorWeight p (14527/20000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (14527/20000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((301039923/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight25Corner1.range
    (RatInterval.point (14527/20000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight25Corner2 : MinorBoxPowers := ⟨⟨(8287194106281,8289162665456),(8287194106281,8289162665456)⟩,⟨(7420052281263,7422851970004),(7420052281263,7422851970004)⟩,⟨(13130090922951,13134617787088),(13130090922951,13134617787088)⟩,⟨(8361943370874,8367085512947),(8361943370874,8367085512947)⟩,⟨(59477798500534,59503005114555),(59510077996599,59535305966727)⟩⟩
private theorem minor310Cell15Weight25Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (301039923/2500000000 : ℝ)≤minorWeight p (18847/20000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (18847/20000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((301039923/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight25Corner2.range
    (RatInterval.point (18847/20000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight25Corner3 : MinorBoxPowers := ⟨⟨(8287194106281,8289162665456),(8287194106281,8289162665456)⟩,⟨(13130090922951,13134617787088),(13130090922951,13134617787088)⟩,⟨(13130090922951,13134617787088),(13130090922951,13134617787088)⟩,⟨(10315752886603,10316858760451),(10315752886603,10316858760451)⟩,⟨(80620524195713,80660520756653),(80663832799818,80703861146089)⟩⟩
private theorem minor310Cell15Weight25Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (301039923/2500000000 : ℝ)≤minorWeight p (18847/20000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (18847/20000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((301039923/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight25Corner3.range
    (RatInterval.point (18847/20000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight25 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(14527/20000:ℚ), (18847/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (301039923/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight25Corner0Sound p hp) (minor310Cell15Weight25Corner1Sound p hp) (minor310Cell15Weight25Corner2Sound p hp) (minor310Cell15Weight25Corner3Sound p hp)


private def minor310Cell15Weight26Corner0 : MinorBoxPowers := ⟨⟨(7420052281263,7422851970004),(7420052281263,7422851970004)⟩,⟨(7420052281263,7422851970004),(7420052281263,7422851970004)⟩,⟨(8287194106281,8289162665456),(8287194106281,8289162665456)⟩,⟨(8028757880984,8034817747629),(8028757880984,8034817747629)⟩,⟨(41022338729204,41036101179640),(41044940689709,41058716097120)⟩⟩
private theorem minor310Cell15Weight26Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1513335297/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (18847/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (18847/20000:ℚ))
  have h0 : (((1513335297/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (18847/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight26Corner1 : MinorBoxPowers := ⟨⟨(7420052281263,7422851970004),(7420052281263,7422851970004)⟩,⟨(13130090922951,13134617787088),(13130090922951,13134617787088)⟩,⟨(8287194106281,8289162665456),(8287194106281,8289162665456)⟩,⟨(9905778765313,9906101024688),(9905778765313,9906101024688)⟩,⟨(59477798500534,59503005114555),(59510077996599,59535305966727)⟩⟩
private theorem minor310Cell15Weight26Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1513335297/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (18847/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (18847/20000:ℚ))
  have h0 : (((1513335297/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (18847/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight26Corner2 : MinorBoxPowers := ⟨⟨(13130090922951,13134617787088),(13130090922951,13134617787088)⟩,⟨(7420052281263,7422851970004),(7420052281263,7422851970004)⟩,⟨(8287194106281,8289162665456),(8287194106281,8289162665456)⟩,⟨(9905778765313,9906101024688),(9905778765313,9906101024688)⟩,⟨(59477798500534,59503005114555),(59510077996599,59535305966727)⟩⟩
private theorem minor310Cell15Weight26Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1513335297/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (18847/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (18847/20000:ℚ))
  have h0 : (((1513335297/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (18847/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight26Corner3 : MinorBoxPowers := ⟨⟨(13130090922951,13134617787088),(13130090922951,13134617787088)⟩,⟨(13130090922951,13134617787088),(13130090922951,13134617787088)⟩,⟨(8287194106281,8289162665456),(8287194106281,8289162665456)⟩,⟨(12213200173739,12221623120527),(12213200173739,12221623120527)⟩,⟨(80620524195713,80660520756653),(80663832799818,80703861146089)⟩⟩
private theorem minor310Cell15Weight26Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1513335297/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (18847/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (18847/20000:ℚ))
  have h0 : (((1513335297/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (18847/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight26 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(14527/20000:ℚ), (18847/20000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1513335297/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(14527/20000:ℚ), (18847/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight26Corner0Sound p hp) (minor310Cell15Weight26Corner1Sound p hp) (minor310Cell15Weight26Corner2Sound p hp) (minor310Cell15Weight26Corner3Sound p hp)


private theorem minor310Cell15Weight27First (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (7273/20000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (7273/20000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (7273/20000 : ℝ)
  have h2 : (⟨(7273/20000:ℚ), (7273/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7273/20000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (102258674523/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (7273/20000:ℚ) (407382983830,409034698092)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(66347656271179/10000000000000:ℚ), (6650677235749/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66347656271179,66506772357490)) (right:=powerIntervalFromScaled (91/50:ℚ) (66347656271179,66506772357490)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(66347656271179/10000000000000:ℚ), (33457903527791/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(76963281274567/10000000000000:ℚ), (38944999706349/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(40738298383/1000000000000:ℚ), (102258674523/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7273/20000:ℚ) (407382983830,409034698092)) (right:=powerIntervalFromScaled (7273/20000:ℚ) (407382983830,409034698092)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(423678303183/2500000000000:ℚ), (212902560357/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(75260060791711/10000000000000:ℚ), (38097643099983/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (75260060791711/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell15Weight27Second (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((7273/20000 : ℝ)^p+(91/50 : ℝ)^p) (7273/20000 : ℝ) := by
  let v0 : ℝ := (7273/20000 : ℝ)
  have h0 : (⟨(7273/20000:ℚ), (7273/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7273/20000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(40738298383/1000000000000:ℚ), (102258674523/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7273/20000:ℚ) (407382983830,409034698092)) (right:=powerIntervalFromScaled (7273/20000:ℚ) (407382983830,409034698092)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(66347656271179/10000000000000:ℚ), (6650677235749/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66347656271179,66506772357490)) (right:=powerIntervalFromScaled (91/50:ℚ) (66347656271179,66506772357490)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(66755039255009/10000000000000:ℚ), (33457903527791/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7743584553581/1000000000000:ℚ), (38944999706349/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(423678303183/2500000000000:ℚ), (212902560357/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(37866312526477/5000000000000:ℚ), (38097643099983/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (37866312526477/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell15Weight27Data : MinorBoxPowers := ⟨⟨(407382983830,409034698092),(407382983830,409034698092)⟩,⟨(407382983830,409034698092),(407382983830,409034698092)⟩,⟨(66347656271179,66506772357490),(66347656271179,66506772357490)⟩,⟨(949011339992,956722379932),(949011339992,956722379932)⟩,⟨(246890202744750,247078391340108),(247896205044488,248085400182265)⟩⟩

private theorem minor310Cell15Weight27 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (7273/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (7273/20000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(19375463/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (7273/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (7273/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell15Weight27First p hp y hy)
  have boundY : minorWeight p (7273/20000 : ℝ) y (91/50 : ℝ)≤minorWeight p (7273/20000 : ℝ) (7273/20000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (7273/20000 : ℝ) y,minorWeight_swap p (7273/20000 : ℝ) (7273/20000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(7273/20000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell15Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell15Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (7273/20000:ℚ)) (RatInterval.point_contains (7273/20000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell15Weight27Data.range (RatInterval.point (7273/20000:ℚ)) (RatInterval.point (7273/20000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((19375463/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell15Weight28First (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (7273/20000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (7273/20000 : ℝ)
  have h2 : (⟨(7273/20000:ℚ), (7273/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7273/20000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(66347656271179/10000000000000:ℚ), (29431768202429/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66347656271179,66506772357490)) (right:=powerIntervalFromScaled (109/50:ℚ) (117360653679470,117727072809716)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(66347656271179/10000000000000:ℚ), (58863536404859/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(76963281274567/10000000000000:ℚ), (8564644546907/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(40738298383/1000000000000:ℚ), (102258674523/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7273/20000:ℚ) (407382983830,409034698092)) (right:=powerIntervalFromScaled (7273/20000:ℚ) (407382983830,409034698092)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(423678303183/2500000000000:ℚ), (212902560357/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(75260060791711/10000000000000:ℚ), (6766979976889/500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (75260060791711/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell15Weight28Second (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((7273/20000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (7273/20000 : ℝ)
  have h0 : (⟨(7273/20000:ℚ), (7273/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7273/20000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(40738298383/1000000000000:ℚ), (102258674523/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7273/20000:ℚ) (407382983830,409034698092)) (right:=powerIntervalFromScaled (7273/20000:ℚ) (407382983830,409034698092)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(40738298383/1000000000000:ℚ), (204517349047/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(236282130621/5000000000000:ℚ), (238058194291/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(66347656271179/10000000000000:ℚ), (6650677235749/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66347656271179,66506772357490)) (right:=powerIntervalFromScaled (91/50:ℚ) (66347656271179,66506772357490)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(34500781261013/1250000000000:ℚ), (276934200096589/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-276461635835347/10000000000000:ℚ), (-137765066849761/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-137765066849761/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell15Weight28Data : MinorBoxPowers := ⟨⟨(407382983830,409034698092),(407382983830,409034698092)⟩,⟨(66347656271179,66506772357490),(66347656271179,66506772357490)⟩,⟨(0,2),(0,2)⟩,⟨(6185271913448,6195491659748),(6185271913448,6195491659748)⟩,⟨(244374246373333,244559921939007),(245365882246106,245552547561952)⟩⟩

private theorem minor310Cell15Weight28 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (7273/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (7273/20000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(126762369/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (7273/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell15Weight28First p hp y hy)
  have boundY : minorWeight p (7273/20000 : ℝ) y (0 : ℝ)≤minorWeight p (7273/20000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (7273/20000 : ℝ) y,minorWeight_swap p (7273/20000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(7273/20000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell15Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell15Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (7273/20000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell15Weight28Data.range (RatInterval.point (7273/20000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((126762369/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell15Weight29Corner0 : MinorBoxPowers := ⟨⟨(6617116396962,6620571629328),(6617116396962,6620571629328)⟩,⟨(6617116396962,6620571629328),(6617116396962,6620571629328)⟩,⟨(32611677154916,32660510877251),(32611677154916,32660510877251)⟩,⟨(7379927909942,7387637015142),(7379927909942,7387637015142)⟩,⟨(129816188332358,129895294834319),(130082035971470,130161367751962)⟩⟩
private theorem minor310Cell15Weight29Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (478188871/10000000000 : ℝ)≤minorWeight p (17553/20000 : ℝ) (17553/20000 : ℝ) (29073/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17553/20000:ℚ))
    (RatInterval.point_contains (17553/20000:ℚ)) (RatInterval.point_contains (29073/20000:ℚ))
  have h0 : (((478188871/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight29Corner0.range
    (RatInterval.point (17553/20000:ℚ)) (RatInterval.point (17553/20000:ℚ))
    (RatInterval.point (29073/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight29Corner1 : MinorBoxPowers := ⟨⟨(6617116396962,6620571629328),(6617116396962,6620571629328)⟩,⟨(32611677154916,32660510877251),(32611677154916,32660510877251)⟩,⟨(32611677154916,32660510877251),(32611677154916,32660510877251)⟩,⟨(13264967899758,13277898003004),(13264967899758,13277898003004)⟩,⟨(276525659505769,276743892242109),(277181273513470,277400179762323)⟩⟩
private theorem minor310Cell15Weight29Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (478188871/10000000000 : ℝ)≤minorWeight p (17553/20000 : ℝ) (29073/20000 : ℝ) (29073/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17553/20000:ℚ))
    (RatInterval.point_contains (29073/20000:ℚ)) (RatInterval.point_contains (29073/20000:ℚ))
  have h0 : (((478188871/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight29Corner1.range
    (RatInterval.point (17553/20000:ℚ)) (RatInterval.point (29073/20000:ℚ))
    (RatInterval.point (29073/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight29Corner2 : MinorBoxPowers := ⟨⟨(32611677154916,32660510877251),(32611677154916,32660510877251)⟩,⟨(6617116396962,6620571629328),(6617116396962,6620571629328)⟩,⟨(32611677154916,32660510877251),(32611677154916,32660510877251)⟩,⟨(13264967899758,13277898003004),(13264967899758,13277898003004)⟩,⟨(276525659505769,276743892242109),(277181273513470,277400179762323)⟩⟩
private theorem minor310Cell15Weight29Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (478188871/10000000000 : ℝ)≤minorWeight p (29073/20000 : ℝ) (17553/20000 : ℝ) (29073/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (29073/20000:ℚ))
    (RatInterval.point_contains (17553/20000:ℚ)) (RatInterval.point_contains (29073/20000:ℚ))
  have h0 : (((478188871/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight29Corner2.range
    (RatInterval.point (29073/20000:ℚ)) (RatInterval.point (17553/20000:ℚ))
    (RatInterval.point (29073/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight29Corner3 : MinorBoxPowers := ⟨⟨(32611677154916,32660510877251),(32611677154916,32660510877251)⟩,⟨(32611677154916,32660510877251),(32611677154916,32660510877251)⟩,⟨(32611677154916,32660510877251),(32611677154916,32660510877251)⟩,⟨(23818085948326,23889471215650),(23818085948326,23889471215650)⟩,⟨(465094481585410,465519045889771),(466267580418506,466693494969661)⟩⟩
private theorem minor310Cell15Weight29Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (478188871/10000000000 : ℝ)≤minorWeight p (29073/20000 : ℝ) (29073/20000 : ℝ) (29073/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (29073/20000:ℚ))
    (RatInterval.point_contains (29073/20000:ℚ)) (RatInterval.point_contains (29073/20000:ℚ))
  have h0 : (((478188871/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight29Corner3.range
    (RatInterval.point (29073/20000:ℚ)) (RatInterval.point (29073/20000:ℚ))
    (RatInterval.point (29073/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight29 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17553/20000:ℚ), (29073/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17553/20000:ℚ), (29073/20000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17553/20000:ℚ), (29073/20000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (478188871/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17553/20000:ℚ), (29073/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight29Corner0Sound p hp) (minor310Cell15Weight29Corner1Sound p hp) (minor310Cell15Weight29Corner2Sound p hp) (minor310Cell15Weight29Corner3Sound p hp)


private def minor310Cell15Weight30Corner0 : MinorBoxPowers := ⟨⟨(3378846121320,3383484219282),(3378846121320,3383484219282)⟩,⟨(7039925832203,7043050325204),(7039925832203,7043050325204)⟩,⟨(13709600467960,13715076920091),(13709600467960,13715076920091)⟩,⟨(5896050771214,5906764608189),(5896050771214,5906764608189)⟩,⟨(44055778692995,44071305951628),(44096482724864,44112034010062)⟩⟩
private theorem minor310Cell15Weight30Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (113265307/1000000000 : ℝ)≤minorWeight p (42581/60000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (42581/60000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((113265307/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight30Corner0.range
    (RatInterval.point (42581/60000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight30Corner1 : MinorBoxPowers := ⟨⟨(3378846121320,3383484219282),(3378846121320,3383484219282)⟩,⟨(13709600467960,13715076920091),(13709600467960,13715076920091)⟩,⟨(13709600467960,13715076920091),(13709600467960,13715076920091)⟩,⟨(7535514209472,7542845038252),(7535514209472,7542845038252)⟩,⟨(66443180635835,66473088502509),(66499817728079,66529764559432)⟩⟩
private theorem minor310Cell15Weight30Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (113265307/1000000000 : ℝ)≤minorWeight p (42581/60000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (42581/60000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((113265307/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight30Corner1.range
    (RatInterval.point (42581/60000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight30Corner2 : MinorBoxPowers := ⟨⟨(8759875903513,8761342318219),(8759875903513,8761342318219)⟩,⟨(7039925832203,7043050325204),(7039925832203,7043050325204)⟩,⟨(13709600467960,13715076920091),(13709600467960,13715076920091)⟩,⟨(8370813331390,8375930412185),(8370813331390,8375930412185)⟩,⟨(61829989703137,61856763291654),(61865506152095,61892303565985)⟩⟩
private theorem minor310Cell15Weight30Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (113265307/1000000000 : ℝ)≤minorWeight p (57541/60000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (57541/60000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((113265307/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight30Corner2.range
    (RatInterval.point (57541/60000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight30Corner3 : MinorBoxPowers := ⟨⟨(8759875903513,8761342318219),(8759875903513,8761342318219)⟩,⟨(13709600467960,13715076920091),(13709600467960,13715076920091)⟩,⟨(13709600467960,13715076920091),(13709600467960,13715076920091)⟩,⟨(10695930740611,10698412420651),(10695930740611,10698412420651)⟩,⟨(87134052113476,87178889662313),(87184414199234,87229289640909)⟩⟩
private theorem minor310Cell15Weight30Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (113265307/1000000000 : ℝ)≤minorWeight p (57541/60000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (57541/60000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((113265307/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight30Corner3.range
    (RatInterval.point (57541/60000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight30 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(42581/60000:ℚ), (57541/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (113265307/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight30Corner0Sound p hp) (minor310Cell15Weight30Corner1Sound p hp) (minor310Cell15Weight30Corner2Sound p hp) (minor310Cell15Weight30Corner3Sound p hp)


private def minor310Cell15Weight31Corner0 : MinorBoxPowers := ⟨⟨(7039925832203,7043050325204),(7039925832203,7043050325204)⟩,⟨(7039925832203,7043050325204),(7039925832203,7043050325204)⟩,⟨(8759875903513,8761342318219),(8759875903513,8761342318219)⟩,⟨(7724031321664,7730889074978),(7724031321664,7730889074978)⟩,⟨(40167245815662,40180520258807),(40190092033149,40203379458913)⟩⟩
private theorem minor310Cell15Weight31Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (144523393/1000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (57541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (57541/60000:ℚ))
  have h0 : (((144523393/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (57541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight31Corner1 : MinorBoxPowers := ⟨⟨(7039925832203,7043050325204),(7039925832203,7043050325204)⟩,⟨(13709600467960,13715076920091),(13709600467960,13715076920091)⟩,⟨(8759875903513,8761342318219),(8759875903513,8761342318219)⟩,⟨(9871785375895,9872223148969),(9871785375895,9872223148969)⟩,⟨(61829989703137,61856763291654),(61865506152095,61892303565985)⟩⟩
private theorem minor310Cell15Weight31Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (144523393/1000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (57541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (57541/60000:ℚ))
  have h0 : (((144523393/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (57541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight31Corner2 : MinorBoxPowers := ⟨⟨(13709600467960,13715076920091),(13709600467960,13715076920091)⟩,⟨(7039925832203,7043050325204),(7039925832203,7043050325204)⟩,⟨(8759875903513,8761342318219),(8759875903513,8761342318219)⟩,⟨(9871785375895,9872223148969),(9871785375895,9872223148969)⟩,⟨(61829989703137,61856763291654),(61865506152095,61892303565985)⟩⟩
private theorem minor310Cell15Weight31Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (144523393/1000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (57541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (57541/60000:ℚ))
  have h0 : (((144523393/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (57541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight31Corner3 : MinorBoxPowers := ⟨⟨(13709600467960,13715076920091),(13709600467960,13715076920091)⟩,⟨(13709600467960,13715076920091),(13709600467960,13715076920091)⟩,⟨(8759875903513,8761342318219),(8759875903513,8761342318219)⟩,⟨(12606672914046,12616746676626),(12606672914046,12616746676626)⟩,⟨(87134052113476,87178889662313),(87184414199234,87229289640909)⟩⟩
private theorem minor310Cell15Weight31Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (144523393/1000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (57541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (57541/60000:ℚ))
  have h0 : (((144523393/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (57541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight31 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(42581/60000:ℚ), (57541/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (144523393/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(42581/60000:ℚ), (57541/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight31Corner0Sound p hp) (minor310Cell15Weight31Corner1Sound p hp) (minor310Cell15Weight31Corner2Sound p hp) (minor310Cell15Weight31Corner3Sound p hp)


private theorem minor310Cell15Weight32First (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (23719/60000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (23719/60000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (23719/60000 : ℝ)
  have h2 : (⟨(23719/60000:ℚ), (23719/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (23719/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (10650661687/200000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (23719/60000:ℚ) (530559841249,532533084350)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(15738219082287/2500000000000:ℚ), (63099655769031/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62952876329148,63099655769031)) (right:=powerIntervalFromScaled (179/100:ℚ) (62952876329148,63099655769031)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(15738219082287/2500000000000:ℚ), (63632188853381/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(73025336541811/10000000000000:ℚ), (9258483478167/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(530559841249/10000000000000:ℚ), (10650661687/200000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23719/60000:ℚ) (530559841249,532533084350)) (right:=powerIntervalFromScaled (23719/60000:ℚ) (530559841249,532533084350)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(441425787919/2000000000000:ℚ), (1108733881617/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(70807868778577/10000000000000:ℚ), (71860738885741/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (70807868778577/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell15Weight32Second (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((23719/60000 : ℝ)^p+(179/100 : ℝ)^p) (23719/60000 : ℝ) := by
  let v0 : ℝ := (23719/60000 : ℝ)
  have h0 : (⟨(23719/60000:ℚ), (23719/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (23719/60000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(530559841249/10000000000000:ℚ), (10650661687/200000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23719/60000:ℚ) (530559841249,532533084350)) (right:=powerIntervalFromScaled (23719/60000:ℚ) (530559841249,532533084350)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(15738219082287/2500000000000:ℚ), (63099655769031/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62952876329148,63099655769031)) (right:=powerIntervalFromScaled (179/100:ℚ) (62952876329148,63099655769031)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(63483436170397/10000000000000:ℚ), (63632188853381/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3682039297883/500000000000:ℚ), (9258483478167/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(441425787919/2000000000000:ℚ), (1108733881617/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(35711659097213/5000000000000:ℚ), (71860738885741/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (35711659097213/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell15Weight32Data : MinorBoxPowers := ⟨⟨(530559841249,532533084350),(530559841249,532533084350)⟩,⟨(530559841249,532533084350),(530559841249,532533084350)⟩,⟨(62952876329148,63099655769031),(62952876329148,63099655769031)⟩,⟨(1152625571405,1161215139398),(1152625571405,1161215139398)⟩,⟨(227719163561357,227888361924258),(228622576724747,228792661604160)⟩⟩

private theorem minor310Cell15Weight32 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (23719/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (23719/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(50993299/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (23719/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (23719/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell15Weight32First p hp y hy)
  have boundY : minorWeight p (23719/60000 : ℝ) y (179/100 : ℝ)≤minorWeight p (23719/60000 : ℝ) (23719/60000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (23719/60000 : ℝ) y,minorWeight_swap p (23719/60000 : ℝ) (23719/60000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(23719/60000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell15Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell15Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (23719/60000:ℚ)) (RatInterval.point_contains (23719/60000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell15Weight32Data.range (RatInterval.point (23719/60000:ℚ)) (RatInterval.point (23719/60000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((50993299/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell15Weight33First (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (23719/60000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (23719/60000 : ℝ)
  have h2 : (⟨(23719/60000:ℚ), (23719/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (23719/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(15738219082287/2500000000000:ℚ), (30732448506223/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62952876329148,63099655769031)) (right:=powerIntervalFromScaled (221/100:ℚ) (122540482167696,122929794024892)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(15738219082287/2500000000000:ℚ), (61464897012447/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(73025336541811/10000000000000:ℚ), (143090280244977/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(530559841249/10000000000000:ℚ), (10650661687/200000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23719/60000:ℚ) (530559841249,532533084350)) (right:=powerIntervalFromScaled (23719/60000:ℚ) (530559841249,532533084350)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(441425787919/2000000000000:ℚ), (1108733881617/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(70807868778577/10000000000000:ℚ), (70441575652691/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (70807868778577/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell15Weight33Second (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((23719/60000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (23719/60000 : ℝ)
  have h0 : (⟨(23719/60000:ℚ), (23719/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (23719/60000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(530559841249/10000000000000:ℚ), (10650661687/200000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23719/60000:ℚ) (530559841249,532533084350)) (right:=powerIntervalFromScaled (23719/60000:ℚ) (530559841249,532533084350)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(530559841249/10000000000000:ℚ), (8320829443/156250000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(76931176981/1250000000000:ℚ), (309934255093/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(15738219082287/2500000000000:ℚ), (63099655769031/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62952876329148,63099655769031)) (right:=powerIntervalFromScaled (179/100:ℚ) (62952876329148,63099655769031)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(52376793105851/2000000000000:ℚ), (131373483311123/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-131065758603199/5000000000000:ℚ), (-261264097019069/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-261264097019069/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell15Weight33Data : MinorBoxPowers := ⟨⟨(530559841249,532533084350),(530559841249,532533084350)⟩,⟨(62952876329148,63099655769031),(62952876329148,63099655769031)⟩,⟨(0,2),(0,2)⟩,⟨(6685979693429,6695235546183),(6685979693429,6695235546183)⟩,⟨(224550686807573,224716782715018),(225437211610905,225604174505615)⟩⟩

private theorem minor310Cell15Weight33 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (23719/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (23719/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(149080719/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (23719/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell15Weight33First p hp y hy)
  have boundY : minorWeight p (23719/60000 : ℝ) y (0 : ℝ)≤minorWeight p (23719/60000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (23719/60000 : ℝ) y,minorWeight_swap p (23719/60000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(23719/60000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell15Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell15Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (23719/60000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell15Weight33Data.range (RatInterval.point (23719/60000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((149080719/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell15Weight34Corner0 : MinorBoxPowers := ⟨⟨(5566600825327,5570724877515),(5566600825327,5570724877515)⟩,⟨(5566600825327,5570724877515),(5566600825327,5570724877515)⟩,⟨(36036123839020,36094647300017),(36036123839020,36094647300017)⟩,⟨(6498466816827,6508099245883),(6498466816827,6508099245883)⟩,⟨(136187075336530,136271615546901),(136511790347491,136596609433486)⟩⟩
private theorem minor310Cell15Weight34Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (408427639/10000000000 : ℝ)≤minorWeight p (49859/60000 : ℝ) (49859/60000 : ℝ) (90019/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (49859/60000:ℚ))
    (RatInterval.point_contains (49859/60000:ℚ)) (RatInterval.point_contains (90019/60000:ℚ))
  have h0 : (((408427639/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight34Corner0.range
    (RatInterval.point (49859/60000:ℚ)) (RatInterval.point (49859/60000:ℚ))
    (RatInterval.point (90019/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight34Corner1 : MinorBoxPowers := ⟨⟨(5566600825327,5570724877515),(5566600825327,5570724877515)⟩,⟨(36036123839020,36094647300017),(36036123839020,36094647300017)⟩,⟨(36036123839020,36094647300017),(36036123839020,36094647300017)⟩,⟨(12915145009557,12926542777564),(12915145009557,12926542777564)⟩,⟨(315128421753857,315386913305045),(315956865821847,316216234212185)⟩⟩
private theorem minor310Cell15Weight34Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (408427639/10000000000 : ℝ)≤minorWeight p (49859/60000 : ℝ) (90019/60000 : ℝ) (90019/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (49859/60000:ℚ))
    (RatInterval.point_contains (90019/60000:ℚ)) (RatInterval.point_contains (90019/60000:ℚ))
  have h0 : (((408427639/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight34Corner1.range
    (RatInterval.point (49859/60000:ℚ)) (RatInterval.point (90019/60000:ℚ))
    (RatInterval.point (90019/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight34Corner2 : MinorBoxPowers := ⟨⟨(36036123839020,36094647300017),(36036123839020,36094647300017)⟩,⟨(5566600825327,5570724877515),(5566600825327,5570724877515)⟩,⟨(36036123839020,36094647300017),(36036123839020,36094647300017)⟩,⟨(12915145009557,12926542777564),(12915145009557,12926542777564)⟩,⟨(315128421753857,315386913305045),(315956865821847,316216234212185)⟩⟩
private theorem minor310Cell15Weight34Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (408427639/10000000000 : ℝ)≤minorWeight p (90019/60000 : ℝ) (49859/60000 : ℝ) (90019/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (90019/60000:ℚ))
    (RatInterval.point_contains (49859/60000:ℚ)) (RatInterval.point_contains (90019/60000:ℚ))
  have h0 : (((408427639/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight34Corner2.range
    (RatInterval.point (90019/60000:ℚ)) (RatInterval.point (49859/60000:ℚ))
    (RatInterval.point (90019/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight34Corner3 : MinorBoxPowers := ⟨⟨(36036123839020,36094647300017),(36036123839020,36094647300017)⟩,⟨(36036123839020,36094647300017),(36036123839020,36094647300017)⟩,⟨(36036123839020,36094647300017),(36036123839020,36094647300017)⟩,⟨(25629752146674,25713066310878),(25629752146674,25713066310878)⟩,⟨(550234703795854,550758989933551),(551739942594657,552266021514337)⟩⟩
private theorem minor310Cell15Weight34Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (408427639/10000000000 : ℝ)≤minorWeight p (90019/60000 : ℝ) (90019/60000 : ℝ) (90019/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (90019/60000:ℚ))
    (RatInterval.point_contains (90019/60000:ℚ)) (RatInterval.point_contains (90019/60000:ℚ))
  have h0 : (((408427639/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight34Corner3.range
    (RatInterval.point (90019/60000:ℚ)) (RatInterval.point (90019/60000:ℚ))
    (RatInterval.point (90019/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight34 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(49859/60000:ℚ), (90019/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(49859/60000:ℚ), (90019/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(49859/60000:ℚ), (90019/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (408427639/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(49859/60000:ℚ), (90019/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight34Corner0Sound p hp) (minor310Cell15Weight34Corner1Sound p hp) (minor310Cell15Weight34Corner2Sound p hp) (minor310Cell15Weight34Corner3Sound p hp)


private def minor310Cell15Weight35Corner0 : MinorBoxPowers := ⟨⟨(3134101095564,3138701583659),(3134101095564,3138701583659)⟩,⟨(6673338807588,6676751981748),(6673338807588,6676751981748)⟩,⟨(14306353489574,14312840240666),(14306353489574,14312840240666)⟩,⟨(5623458222654,5634593210986),(5623458222654,5634593210986)⟩,⟨(44010972474101,44026473295091),(44055537031975,44071064147989)⟩⟩
private theorem minor310Cell15Weight35Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1063348663/10000000000 : ℝ)≤minorWeight p (41581/60000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41581/60000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1063348663/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight35Corner0.range
    (RatInterval.point (41581/60000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight35Corner1 : MinorBoxPowers := ⟨⟨(3134101095564,3138701583659),(3134101095564,3138701583659)⟩,⟨(14306353489574,14312840240666),(14306353489574,14312840240666)⟩,⟨(14306353489574,14312840240666),(14306353489574,14312840240666)⟩,⟨(7445869513373,7453419654352),(7445869513373,7453419654352)⟩,⟨(69925292082316,69957616516519),(69990471624762,70022841692952)⟩⟩
private theorem minor310Cell15Weight35Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1063348663/10000000000 : ℝ)≤minorWeight p (41581/60000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41581/60000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1063348663/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight35Corner1.range
    (RatInterval.point (41581/60000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight35Corner2 : MinorBoxPowers := ⟨⟨(9250672726729,9251583674179),(9250672726729,9251583674179)⟩,⟨(6673338807588,6676751981748),(6673338807588,6676751981748)⟩,⟨(14306353489574,14312840240666),(14306353489574,14312840240666)⟩,⟨(8374008052393,8379116098900),(8374008052393,8379116098900)⟩,⟨(64394345669322,64422851794643),(64433119858266,64461652369157)⟩⟩
private theorem minor310Cell15Weight35Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1063348663/10000000000 : ℝ)≤minorWeight p (58541/60000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (58541/60000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1063348663/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight35Corner2.range
    (RatInterval.point (58541/60000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight35Corner3 : MinorBoxPowers := ⟨⟨(9250672726729,9251583674179),(9250672726729,9251583674179)⟩,⟨(14306353489574,14312840240666),(14306353489574,14312840240666)⟩,⟨(14306353489574,14312840240666),(14306353489574,14312840240666)⟩,⟨(11083864669388,11087798431736),(11083864669388,11087798431736)⟩,⟨(94071471619650,94121592463145),(94129554240387,94179719844161)⟩⟩
private theorem minor310Cell15Weight35Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1063348663/10000000000 : ℝ)≤minorWeight p (58541/60000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (58541/60000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1063348663/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight35Corner3.range
    (RatInterval.point (58541/60000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight35 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41581/60000:ℚ), (58541/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1063348663/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight35Corner0Sound p hp) (minor310Cell15Weight35Corner1Sound p hp) (minor310Cell15Weight35Corner2Sound p hp) (minor310Cell15Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell15Weight36Corner0 : MinorBoxPowers := ⟨⟨(6673338807588,6676751981748),(6673338807588,6676751981748)⟩,⟨(6673338807588,6676751981748),(6673338807588,6676751981748)⟩,⟨(9250672726729,9251583674179),(9250672726729,9251583674179)⟩,⟨(7426012240761,7433610462780),(7426012240761,7433610462780)⟩,⟨(39452226612078,39465096308102),(39474971225824,39487853749615)⟩⟩
private theorem minor310Cell15Weight36Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (172638809/1250000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (58541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (58541/60000:ℚ))
  have h0 : (((172638809/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (58541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight36Corner1 : MinorBoxPowers := ⟨⟨(6673338807588,6676751981748),(6673338807588,6676751981748)⟩,⟨(14306353489574,14312840240666),(14306353489574,14312840240666)⟩,⟨(9250672726729,9251583674179),(9250672726729,9251583674179)⟩,⟨(9832582720481,9833153211141),(9832582720481,9833153211141)⟩,⟨(64394345669322,64422851794643),(64433119858266,64461652369157)⟩⟩
private theorem minor310Cell15Weight36Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (172638809/1250000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (58541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (58541/60000:ℚ))
  have h0 : (((172638809/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (58541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight36Corner2 : MinorBoxPowers := ⟨⟨(14306353489574,14312840240666),(14306353489574,14312840240666)⟩,⟨(6673338807588,6676751981748),(6673338807588,6676751981748)⟩,⟨(9250672726729,9251583674179),(9250672726729,9251583674179)⟩,⟨(9832582720481,9833153211141),(9832582720481,9833153211141)⟩,⟨(64394345669322,64422851794643),(64433119858266,64461652369157)⟩⟩
private theorem minor310Cell15Weight36Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (172638809/1250000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (58541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (58541/60000:ℚ))
  have h0 : (((172638809/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (58541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight36Corner3 : MinorBoxPowers := ⟨⟨(14306353489574,14312840240666),(14306353489574,14312840240666)⟩,⟨(14306353489574,14312840240666),(14306353489574,14312840240666)⟩,⟨(9250672726729,9251583674179),(9250672726729,9251583674179)⟩,⟨(13007259737095,13019057849711),(13007259737095,13019057849711)⟩,⟨(94071471619650,94121592463145),(94129554240387,94179719844161)⟩⟩
private theorem minor310Cell15Weight36Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (172638809/1250000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (58541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (58541/60000:ℚ))
  have h0 : (((172638809/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (58541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight36 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41581/60000:ℚ), (58541/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (172638809/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41581/60000:ℚ), (58541/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight36Corner0Sound p hp) (minor310Cell15Weight36Corner1Sound p hp) (minor310Cell15Weight36Corner2Sound p hp) (minor310Cell15Weight36Corner3Sound p hp)


private theorem minor310Cell15Weight37First (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (25619/60000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (25619/60000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (25619/60000 : ℝ)
  have h2 : (⟨(25619/60000:ℚ), (25619/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25619/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (8491971553/125000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (25619/60000:ℚ) (677049094123,679357724240)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(59678792906427/10000000000000:ℚ), (59813894581497/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59678792906427,59813894581497)) (right:=powerIntervalFromScaled (44/25:ℚ) (59678792906427,59813894581497)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(59678792906427/10000000000000:ℚ), (60493252305737/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(13845479954291/2000000000000:ℚ), (35207072841939/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(677049094123/10000000000000:ℚ), (8491971553/125000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25619/60000:ℚ) (677049094123,679357724240)) (right:=powerIntervalFromScaled (25619/60000:ℚ) (677049094123,679357724240)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2816524231551/10000000000000:ℚ), (353605695467/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(66398554207719/10000000000000:ℚ), (67597621452327/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (66398554207719/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell15Weight37Second (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((25619/60000 : ℝ)^p+(44/25 : ℝ)^p) (25619/60000 : ℝ) := by
  let v0 : ℝ := (25619/60000 : ℝ)
  have h0 : (⟨(25619/60000:ℚ), (25619/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25619/60000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(677049094123/10000000000000:ℚ), (8491971553/125000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25619/60000:ℚ) (677049094123,679357724240)) (right:=powerIntervalFromScaled (25619/60000:ℚ) (677049094123,679357724240)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(59678792906427/10000000000000:ℚ), (59813894581497/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59678792906427,59813894581497)) (right:=powerIntervalFromScaled (44/25:ℚ) (59678792906427,59813894581497)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1207116840011/200000000000:ℚ), (60493252305737/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(35006388360319/5000000000000:ℚ), (35207072841939/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2816524231551/10000000000000:ℚ), (353605695467/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(33591965578451/5000000000000:ℚ), (67597621452327/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (33591965578451/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell15Weight37Data : MinorBoxPowers := ⟨⟨(677049094123,679357724240),(677049094123,679357724240)⟩,⟨(677049094123,679357724240),(677049094123,679357724240)⟩,⟨(59678792906427,59813894581497),(59678792906427,59813894581497)⟩,⟨(1379102765838,1388523844444),(1379102765838,1388523844444)⟩,⟨(210151116197849,210303248877431),(210961679900738,211114592493671)⟩⟩

private theorem minor310Cell15Weight37 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (25619/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (25619/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(33036319/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (25619/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (25619/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell15Weight37First p hp y hy)
  have boundY : minorWeight p (25619/60000 : ℝ) y (44/25 : ℝ)≤minorWeight p (25619/60000 : ℝ) (25619/60000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (25619/60000 : ℝ) y,minorWeight_swap p (25619/60000 : ℝ) (25619/60000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(25619/60000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell15Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell15Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (25619/60000:ℚ)) (RatInterval.point_contains (25619/60000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell15Weight37Data.range (RatInterval.point (25619/60000:ℚ)) (RatInterval.point (25619/60000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((33036319/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell15Weight38First (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (25619/60000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (25619/60000 : ℝ)
  have h2 : (⟨(25619/60000:ℚ), (25619/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25619/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(59678792906427/10000000000000:ℚ), (128287614641/10000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59678792906427,59813894581497)) (right:=powerIntervalFromScaled (56/25:ℚ) (127874437972938,128287614641000)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(59678792906427/10000000000000:ℚ), (64143807320501/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(13845479954291/2000000000000:ℚ), (149326783442127/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(677049094123/10000000000000:ℚ), (8491971553/125000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25619/60000:ℚ) (677049094123,679357724240)) (right:=powerIntervalFromScaled (25619/60000:ℚ) (677049094123,679357724240)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2816524231551/10000000000000:ℚ), (353605695467/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(66398554207719/10000000000000:ℚ), (9156891200661/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (66398554207719/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell15Weight38Second (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((25619/60000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (25619/60000 : ℝ)
  have h0 : (⟨(25619/60000:ℚ), (25619/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25619/60000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(677049094123/10000000000000:ℚ), (8491971553/125000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25619/60000:ℚ) (677049094123,679357724240)) (right:=powerIntervalFromScaled (25619/60000:ℚ) (677049094123,679357724240)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(677049094123/10000000000000:ℚ), (339678862121/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(392688474591/5000000000000:ℚ), (395386195509/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(59678792906427/10000000000000:ℚ), (59813894581497/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59678792906427,59813894581497)) (right:=powerIntervalFromScaled (44/25:ℚ) (59678792906427,59813894581497)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(15516486155671/625000000000:ℚ), (124532528518677/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-62069920022043/2500000000000:ℚ), (-123736503049859/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-123736503049859/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell15Weight38Data : MinorBoxPowers := ⟨⟨(677049094123,679357724240),(677049094123,679357724240)⟩,⟨(59678792906427,59813894581497),(59678792906427,59813894581497)⟩,⟨(0,2),(0,2)⟩,⟨(7170923015057,7179122529439),(7170923015057,7179122529439)⟩,⟨(206241259498722,206389640664323),(207032371196364,207181510022867)⟩⟩

private theorem minor310Cell15Weight38 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (25619/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (25619/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(17404671/500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (25619/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell15Weight38First p hp y hy)
  have boundY : minorWeight p (25619/60000 : ℝ) y (0 : ℝ)≤minorWeight p (25619/60000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (25619/60000 : ℝ) y,minorWeight_swap p (25619/60000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(25619/60000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell15Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell15Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (25619/60000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell15Weight38Data.range (RatInterval.point (25619/60000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((17404671/500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell15Weight39Corner0 : MinorBoxPowers := ⟨⟨(4636293576442,4640801175949),(4636293576442,4640801175949)⟩,⟨(4636293576442,4640801175949),(4636293576442,4640801175949)⟩,⟨(39698546488834,39767889964110),(39698546488834,39767889964110)⟩,⟨(5680362886567,5691413631111),(5680362886567,5691413631111)⟩,⟨(145059047840960,145151272357725),(145450027075124,145542593260581)⟩⟩
private theorem minor310Cell15Weight39Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (86573059/2500000000 : ℝ)≤minorWeight p (47059/60000 : ℝ) (47059/60000 : ℝ) (92819/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47059/60000:ℚ))
    (RatInterval.point_contains (47059/60000:ℚ)) (RatInterval.point_contains (92819/60000:ℚ))
  have h0 : (((86573059/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight39Corner0.range
    (RatInterval.point (47059/60000:ℚ)) (RatInterval.point (47059/60000:ℚ))
    (RatInterval.point (92819/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight39Corner1 : MinorBoxPowers := ⟨⟨(4636293576442,4640801175949),(4636293576442,4640801175949)⟩,⟨(39698546488834,39767889964110),(39698546488834,39767889964110)⟩,⟨(39698546488834,39767889964110),(39698546488834,39767889964110)⟩,⟨(12514497364962,12524180540808),(12514497364962,12524180540808)⟩,⟨(360044078917647,360350823594737),(361077572190759,361385443523932)⟩⟩
private theorem minor310Cell15Weight39Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (86573059/2500000000 : ℝ)≤minorWeight p (47059/60000 : ℝ) (92819/60000 : ℝ) (92819/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47059/60000:ℚ))
    (RatInterval.point_contains (92819/60000:ℚ)) (RatInterval.point_contains (92819/60000:ℚ))
  have h0 : (((86573059/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight39Corner1.range
    (RatInterval.point (47059/60000:ℚ)) (RatInterval.point (92819/60000:ℚ))
    (RatInterval.point (92819/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight39Corner2 : MinorBoxPowers := ⟨⟨(39698546488834,39767889964110),(39698546488834,39767889964110)⟩,⟨(4636293576442,4640801175949),(4636293576442,4640801175949)⟩,⟨(39698546488834,39767889964110),(39698546488834,39767889964110)⟩,⟨(12514497364962,12524180540808),(12514497364962,12524180540808)⟩,⟨(360044078917647,360350823594737),(361077572190759,361385443523932)⟩⟩
private theorem minor310Cell15Weight39Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (86573059/2500000000 : ℝ)≤minorWeight p (92819/60000 : ℝ) (47059/60000 : ℝ) (92819/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (92819/60000:ℚ))
    (RatInterval.point_contains (47059/60000:ℚ)) (RatInterval.point_contains (92819/60000:ℚ))
  have h0 : (((86573059/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight39Corner2.range
    (RatInterval.point (92819/60000:ℚ)) (RatInterval.point (47059/60000:ℚ))
    (RatInterval.point (92819/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight39Corner3 : MinorBoxPowers := ⟨⟨(39698546488834,39767889964110),(39698546488834,39767889964110)⟩,⟨(39698546488834,39767889964110),(39698546488834,39767889964110)⟩,⟨(39698546488834,39767889964110),(39698546488834,39767889964110)⟩,⟨(27517354114205,27613570004413),(27517354114205,27613570004413)⟩,⟨(647617159801620,648259338568246),(649522765485436,650167287810930)⟩⟩
private theorem minor310Cell15Weight39Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (86573059/2500000000 : ℝ)≤minorWeight p (92819/60000 : ℝ) (92819/60000 : ℝ) (92819/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (92819/60000:ℚ))
    (RatInterval.point_contains (92819/60000:ℚ)) (RatInterval.point_contains (92819/60000:ℚ))
  have h0 : (((86573059/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight39Corner3.range
    (RatInterval.point (92819/60000:ℚ)) (RatInterval.point (92819/60000:ℚ))
    (RatInterval.point (92819/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight39 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47059/60000:ℚ), (92819/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47059/60000:ℚ), (92819/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47059/60000:ℚ), (92819/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (86573059/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47059/60000:ℚ), (92819/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight39Corner0Sound p hp) (minor310Cell15Weight39Corner1Sound p hp) (minor310Cell15Weight39Corner2Sound p hp) (minor310Cell15Weight39Corner3Sound p hp)


private def minor310Cell15Weight40Corner0 : MinorBoxPowers := ⟨⟨(2901767472571,2906309906070),(2901767472571,2906309906070)⟩,⟨(6320027441930,6323694772981),(6320027441930,6323694772981)⟩,⟨(14920621806460,14928181472474),(14920621806460,14928181472474)⟩,⟨(5358045145330,5369546628841),(5358045145330,5369546628841)⟩,⟨(44098959014108,44114511761286),(44147463855749,44163045246426)⟩⟩
private theorem minor310Cell15Weight40Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (249117763/2500000000 : ℝ)≤minorWeight p (13527/20000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (13527/20000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((249117763/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight40Corner0.range
    (RatInterval.point (13527/20000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight40Corner1 : MinorBoxPowers := ⟨⟨(2901767472571,2906309906070),(2901767472571,2906309906070)⟩,⟨(14920621806460,14928181472474),(14920621806460,14928181472474)⟩,⟨(14920621806460,14928181472474),(14920621806460,14928181472474)⟩,⟨(7350803310661,7358581983981),(7350803310661,7358581983981)⟩,⟨(73658862916511,73693824204461),(73733343414704,73768357770507)⟩⟩
private theorem minor310Cell15Weight40Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (249117763/2500000000 : ℝ)≤minorWeight p (13527/20000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (13527/20000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((249117763/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight40Corner1.range
    (RatInterval.point (13527/20000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight40Corner2 : MinorBoxPowers := ⟨⟨(9759951542471,9760251349809),(9759951542471,9760251349809)⟩,⟨(6320027441930,6323694772981),(6320027441930,6323694772981)⟩,⟨(14920621806460,14928181472474),(14920621806460,14928181472474)⟩,⟨(8371526618136,8376641682204),(8371526618136,8376641682204)⟩,⟨(67180518381518,67210934409819),(67222577667707,67253022740829)⟩⟩
private theorem minor310Cell15Weight40Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (249117763/2500000000 : ℝ)≤minorWeight p (19847/20000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (19847/20000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((249117763/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight40Corner2.range
    (RatInterval.point (19847/20000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight40Corner3 : MinorBoxPowers := ⟨⟨(9759951542471,9760251349809),(9759951542471,9760251349809)⟩,⟨(14920621806460,14928181472474),(14920621806460,14928181472474)⟩,⟨(14920621806460,14928181472474),(14920621806460,14928181472474)⟩,⟨(11479592008352,11485055446674),(11479592008352,11485055446674)⟩,⟨(101453817215267,101509693737083),(101520329607614,101576258581290)⟩⟩
private theorem minor310Cell15Weight40Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (249117763/2500000000 : ℝ)≤minorWeight p (19847/20000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (19847/20000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((249117763/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight40Corner3.range
    (RatInterval.point (19847/20000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight40 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(13527/20000:ℚ), (19847/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (249117763/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight40Corner0Sound p hp) (minor310Cell15Weight40Corner1Sound p hp) (minor310Cell15Weight40Corner2Sound p hp) (minor310Cell15Weight40Corner3Sound p hp)


private def minor310Cell15Weight41Corner0 : MinorBoxPowers := ⟨⟨(6320027441930,6323694772981),(6320027441930,6323694772981)⟩,⟨(6320027441930,6323694772981),(6320027441930,6323694772981)⟩,⟨(9759951542471,9760251349809),(9759951542471,9760251349809)⟩,⟨(7134663555096,7142946039588),(7134663555096,7142946039588)⟩,⟨(38873913677275,38886458262135),(38896221856111,38908778944260)⟩⟩
private theorem minor310Cell15Weight41Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (66034089/500000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (19847/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (19847/20000:ℚ))
  have h0 : (((66034089/500000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (19847/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight41Corner1 : MinorBoxPowers := ⟨⟨(6320027441930,6323694772981),(6320027441930,6323694772981)⟩,⟨(14920621806460,14928181472474),(14920621806460,14928181472474)⟩,⟨(9759951542471,9760251349809),(9759951542471,9760251349809)⟩,⟨(9788179654843,9788899822033),(9788179654843,9788899822033)⟩,⟨(67180518381518,67210934409819),(67222577667707,67253022740829)⟩⟩
private theorem minor310Cell15Weight41Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (66034089/500000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (19847/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (19847/20000:ℚ))
  have h0 : (((66034089/500000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (19847/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight41Corner2 : MinorBoxPowers := ⟨⟨(14920621806460,14928181472474),(14920621806460,14928181472474)⟩,⟨(6320027441930,6323694772981),(6320027441930,6323694772981)⟩,⟨(9759951542471,9760251349809),(9759951542471,9760251349809)⟩,⟨(9788179654843,9788899822033),(9788179654843,9788899822033)⟩,⟨(67180518381518,67210934409819),(67222577667707,67253022740829)⟩⟩
private theorem minor310Cell15Weight41Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (66034089/500000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (19847/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (19847/20000:ℚ))
  have h0 : (((66034089/500000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (19847/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight41Corner3 : MinorBoxPowers := ⟨⟨(14920621806460,14928181472474),(14920621806460,14928181472474)⟩,⟨(14920621806460,14928181472474),(14920621806460,14928181472474)⟩,⟨(9759951542471,9760251349809),(9759951542471,9760251349809)⟩,⟨(13414991404768,13428588498342),(13414991404768,13428588498342)⟩,⟨(101453817215267,101509693737083),(101520329607614,101576258581290)⟩⟩
private theorem minor310Cell15Weight41Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (66034089/500000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (19847/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (19847/20000:ℚ))
  have h0 : (((66034089/500000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (19847/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight41 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(13527/20000:ℚ), (19847/20000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (66034089/500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(13527/20000:ℚ), (19847/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight41Corner0Sound p hp) (minor310Cell15Weight41Corner1Sound p hp) (minor310Cell15Weight41Corner2Sound p hp) (minor310Cell15Weight41Corner3Sound p hp)


private theorem minor310Cell15Weight42First (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (9173/20000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (9173/20000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (9173/20000 : ℝ)
  have h2 : (⟨(9173/20000:ℚ), (9173/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9173/20000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (425844675557/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (9173/20000:ℚ) (849038028505,851689351114)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(56523062679557/10000000000000:ℚ), (56647124634807/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56523062679557,56647124634807)) (right:=powerIntervalFromScaled (173/100:ℚ) (56523062679557,56647124634807)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(56523062679557/10000000000000:ℚ), (57498813985921/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(32783376354143/5000000000000:ℚ), (66928619479613/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(169807605701/2000000000000:ℚ), (425844675557/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9173/20000:ℚ) (849038028505,851689351114)) (right:=powerIntervalFromScaled (9173/20000:ℚ) (849038028505,851689351114)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(176599909929/500000000000:ℚ), (3546434458039/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(62020318250247/10000000000000:ℚ), (63396621281033/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (62020318250247/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell15Weight42Second (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((9173/20000 : ℝ)^p+(173/100 : ℝ)^p) (9173/20000 : ℝ) := by
  let v0 : ℝ := (9173/20000 : ℝ)
  have h0 : (⟨(9173/20000:ℚ), (9173/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9173/20000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(169807605701/2000000000000:ℚ), (425844675557/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9173/20000:ℚ) (849038028505,851689351114)) (right:=powerIntervalFromScaled (9173/20000:ℚ) (849038028505,851689351114)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(56523062679557/10000000000000:ℚ), (56647124634807/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56523062679557,56647124634807)) (right:=powerIntervalFromScaled (173/100:ℚ) (56523062679557,56647124634807)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(28686050354031/5000000000000:ℚ), (57498813985921/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(66551636821351/10000000000000:ℚ), (66928619479613/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(176599909929/500000000000:ℚ), (3546434458039/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(3937825147707/625000000000:ℚ), (63396621281033/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (3937825147707/625000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell15Weight42Data : MinorBoxPowers := ⟨⟨(849038028505,851689351114),(849038028505,851689351114)⟩,⟨(849038028505,851689351114),(849038028505,851689351114)⟩,⟨(56523062679557,56647124634807),(56523062679557,56647124634807)⟩,⟨(1629028544200,1639218485610),(1629028544200,1639218485610)⟩,⟨(194109703765314,194246558449074),(194836371963322,194973912102911)⟩⟩

private theorem minor310Cell15Weight42 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (9173/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (9173/20000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(16889609/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (9173/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (9173/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell15Weight42First p hp y hy)
  have boundY : minorWeight p (9173/20000 : ℝ) y (173/100 : ℝ)≤minorWeight p (9173/20000 : ℝ) (9173/20000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (9173/20000 : ℝ) y,minorWeight_swap p (9173/20000 : ℝ) (9173/20000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(9173/20000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell15Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell15Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (9173/20000:ℚ)) (RatInterval.point_contains (9173/20000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell15Weight42Data.range (RatInterval.point (9173/20000:ℚ)) (RatInterval.point (9173/20000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((16889609/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell15Weight43First (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (9173/20000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (9173/20000 : ℝ)
  have h2 : (⟨(9173/20000:ℚ), (9173/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9173/20000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(56523062679557/10000000000000:ℚ), (26760597614867/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56523062679557,56647124634807)) (right:=powerIntervalFromScaled (227/100:ℚ) (133364950691193,133802988074335)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(56523062679557/10000000000000:ℚ), (133802988074337/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(32783376354143/5000000000000:ℚ), (155746678118529/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(169807605701/2000000000000:ℚ), (425844675557/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9173/20000:ℚ) (849038028505,851689351114)) (right:=powerIntervalFromScaled (9173/20000:ℚ) (849038028505,851689351114)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(176599909929/500000000000:ℚ), (3546434458039/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(62020318250247/10000000000000:ℚ), (152214679919949/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (62020318250247/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell15Weight43Second (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((9173/20000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (9173/20000 : ℝ)
  have h0 : (⟨(9173/20000:ℚ), (9173/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9173/20000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(169807605701/2000000000000:ℚ), (425844675557/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9173/20000:ℚ) (849038028505,851689351114)) (right:=powerIntervalFromScaled (9173/20000:ℚ) (849038028505,851689351114)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(169807605701/2000000000000:ℚ), (212922337779/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(196976822613/2000000000000:ℚ), (9913664047/100000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(56523062679557/10000000000000:ℚ), (56647124634807/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56523062679557,56647124634807)) (right:=powerIntervalFromScaled (173/100:ℚ) (56523062679557,56647124634807)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(235135940746957/10000000000000:ℚ), (235878626979337/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-7340429464571/312500000000:ℚ), (-234144574342257/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-234144574342257/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell15Weight43Data : MinorBoxPowers := ⟨⟨(849038028505,851689351114),(849038028505,851689351114)⟩,⟨(56523062679557,56647124634807),(56523062679557,56647124634807)⟩,⟨(0,2),(0,2)⟩,⟨(7639237480654,7646309995314),(7639237480654,7646309995314)⟩,⟨(189367885337847,189500283129814),(190072545757090,190205604098070)⟩⟩

private theorem minor310Cell15Weight43 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (9173/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (9173/20000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(80756143/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (9173/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell15Weight43First p hp y hy)
  have boundY : minorWeight p (9173/20000 : ℝ) y (0 : ℝ)≤minorWeight p (9173/20000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (9173/20000 : ℝ) y,minorWeight_swap p (9173/20000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(9173/20000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell15Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell15Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (9173/20000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell15Weight43Data.range (RatInterval.point (9173/20000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((80756143/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell15Weight44Corner0 : MinorBoxPowers := ⟨⟨(3818374289589,3823024627713),(3818374289589,3823024627713)⟩,⟨(3818374289589,3823024627713),(3818374289589,3823024627713)⟩,⟨(43607552543369,43688917540946),(43607552543369,43688917540946)⟩,⟨(4924425904748,4936427970918),(4924425904748,4936427970918)⟩,⟨(156574042568552,156676432051041),(157040706375240,157143512160024)⟩⟩
private theorem minor310Cell15Weight44Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (291673799/10000000000 : ℝ)≤minorWeight p (14753/20000 : ℝ) (14753/20000 : ℝ) (31873/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (14753/20000:ℚ))
    (RatInterval.point_contains (14753/20000:ℚ)) (RatInterval.point_contains (31873/20000:ℚ))
  have h0 : (((291673799/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight44Corner0.range
    (RatInterval.point (14753/20000:ℚ)) (RatInterval.point (14753/20000:ℚ))
    (RatInterval.point (31873/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight44Corner1 : MinorBoxPowers := ⟨⟨(3818374289589,3823024627713),(3818374289589,3823024627713)⟩,⟨(43607552543369,43688917540946),(43607552543369,43688917540946)⟩,⟨(43607552543369,43688917540946),(43607552543369,43688917540946)⟩,⟨(12063747005687,12071554348753),(12063747005687,12071554348753)⟩,⟨(411962437449539,412326613445811),(413238459646825,413604067616719)⟩⟩
private theorem minor310Cell15Weight44Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (291673799/10000000000 : ℝ)≤minorWeight p (14753/20000 : ℝ) (31873/20000 : ℝ) (31873/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (14753/20000:ℚ))
    (RatInterval.point_contains (31873/20000:ℚ)) (RatInterval.point_contains (31873/20000:ℚ))
  have h0 : (((291673799/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight44Corner1.range
    (RatInterval.point (14753/20000:ℚ)) (RatInterval.point (31873/20000:ℚ))
    (RatInterval.point (31873/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight44Corner2 : MinorBoxPowers := ⟨⟨(43607552543369,43688917540946),(43607552543369,43688917540946)⟩,⟨(3818374289589,3823024627713),(3818374289589,3823024627713)⟩,⟨(43607552543369,43688917540946),(43607552543369,43688917540946)⟩,⟨(12063747005687,12071554348753),(12063747005687,12071554348753)⟩,⟨(411962437449539,412326613445811),(413238459646825,413604067616719)⟩⟩
private theorem minor310Cell15Weight44Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (291673799/10000000000 : ℝ)≤minorWeight p (31873/20000 : ℝ) (14753/20000 : ℝ) (31873/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (31873/20000:ℚ))
    (RatInterval.point_contains (14753/20000:ℚ)) (RatInterval.point_contains (31873/20000:ℚ))
  have h0 : (((291673799/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight44Corner2.range
    (RatInterval.point (31873/20000:ℚ)) (RatInterval.point (14753/20000:ℚ))
    (RatInterval.point (31873/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight44Corner3 : MinorBoxPowers := ⟨⟨(43607552543369,43688917540946),(43607552543369,43688917540946)⟩,⟨(43607552543369,43688917540946),(43607552543369,43688917540946)⟩,⟨(43607552543369,43688917540946),(43607552543369,43688917540946)⟩,⟨(29481639897243,29591758961044),(29481639897243,29591758961044)⟩,⟨(758551810109967,759332521757421),(760936118934997,761719852615893)⟩⟩
private theorem minor310Cell15Weight44Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (291673799/10000000000 : ℝ)≤minorWeight p (31873/20000 : ℝ) (31873/20000 : ℝ) (31873/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (31873/20000:ℚ))
    (RatInterval.point_contains (31873/20000:ℚ)) (RatInterval.point_contains (31873/20000:ℚ))
  have h0 : (((291673799/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight44Corner3.range
    (RatInterval.point (31873/20000:ℚ)) (RatInterval.point (31873/20000:ℚ))
    (RatInterval.point (31873/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight44 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(14753/20000:ℚ), (31873/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(14753/20000:ℚ), (31873/20000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(14753/20000:ℚ), (31873/20000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (291673799/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(14753/20000:ℚ), (31873/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight44Corner0Sound p hp) (minor310Cell15Weight44Corner1Sound p hp) (minor310Cell15Weight44Corner2Sound p hp) (minor310Cell15Weight44Corner3Sound p hp)


private def minor310Cell15Weight45Corner0 : MinorBoxPowers := ⟨⟨(2681498508409,2685964186502),(2681498508409,2685964186502)⟩,⟨(5979728706114,5983617246335),(5979728706114,5983617246335)⟩,⟨(15552677820407,15561374941082),(15552677820407,15561374941082)⟩,⟨(5099765016209,5111579828696),(5099765016209,5111579828696)⟩,⟨(44319021673661,44334704475723),(44371576532220,44387290432172)⟩⟩
private theorem minor310Cell15Weight45Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (932189053/10000000000 : ℝ)≤minorWeight p (39581/60000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (39581/60000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((932189053/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight45Corner0.range
    (RatInterval.point (39581/60000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight45Corner1 : MinorBoxPowers := ⟨⟨(2681498508409,2685964186502),(2681498508409,2685964186502)⟩,⟨(15552677820407,15561374941082),(15552677820407,15561374941082)⟩,⟨(15552677820407,15561374941082),(15552677820407,15561374941082)⟩,⟨(7250347496545,7258363077062),(7250347496545,7258363077062)⟩,⟨(77655152074925,77692985591279),(77739756219839,77777651080977)⟩⟩
private theorem minor310Cell15Weight45Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (932189053/10000000000 : ℝ)≤minorWeight p (39581/60000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (39581/60000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((932189053/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight45Corner1.range
    (RatInterval.point (39581/60000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight45Corner2 : MinorBoxPowers := ⟨⟨(10287710959573,10288080346850),(10287710959573,10288080346850)⟩,⟨(5979728706114,5983617246335),(5979728706114,5983617246335)⟩,⟨(15552677820407,15561374941082),(15552677820407,15561374941082)⟩,⟨(8363369739866,8368507854036),(8363369739866,8368507854036)⟩,⟨(70197349792713,70229864797537),(70245471712329,70278020451657)⟩⟩
private theorem minor310Cell15Weight45Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (932189053/10000000000 : ℝ)≤minorWeight p (60541/60000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (60541/60000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((932189053/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight45Corner2.range
    (RatInterval.point (60541/60000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight45Corner3 : MinorBoxPowers := ⟨⟨(10287710959573,10288080346850),(10287710959573,10288080346850)⟩,⟨(15552677820407,15561374941082),(15552677820407,15561374941082)⟩,⟨(15552677820407,15561374941082),(15552677820407,15561374941082)⟩,⟨(11883149721506,11890221738335),(11883149721506,11890221738335)⟩,⟨(109301205183261,109363339952243),(109380185209460,109442383662380)⟩⟩
private theorem minor310Cell15Weight45Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (932189053/10000000000 : ℝ)≤minorWeight p (60541/60000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (60541/60000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((932189053/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight45Corner3.range
    (RatInterval.point (60541/60000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight45 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(39581/60000:ℚ), (60541/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (932189053/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight45Corner0Sound p hp) (minor310Cell15Weight45Corner1Sound p hp) (minor310Cell15Weight45Corner2Sound p hp) (minor310Cell15Weight45Corner3Sound p hp)


private def minor310Cell15Weight46Corner0 : MinorBoxPowers := ⟨⟨(5979728706114,5983617246335),(5979728706114,5983617246335)⟩,⟨(5979728706114,5983617246335),(5979728706114,5983617246335)⟩,⟨(10287710959573,10288080346850),(10287710959573,10288080346850)⟩,⟨(6849947754214,6858859515690),(6849947754214,6858859515690)⟩,⟨(38428409783910,38440705312439),(38452103103289,38464411846635)⟩⟩
private theorem minor310Cell15Weight46Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1263669333/10000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (60541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (60541/60000:ℚ))
  have h0 : (((1263669333/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (60541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight46Corner1 : MinorBoxPowers := ⟨⟨(5979728706114,5983617246335),(5979728706114,5983617246335)⟩,⟨(15552677820407,15561374941082),(15552677820407,15561374941082)⟩,⟨(10287710959573,10288080346850),(10287710959573,10288080346850)⟩,⟨(9738586266891,9739472790772),(9738586266891,9739472790772)⟩,⟨(70197349792713,70229864797537),(70245471712329,70278020451657)⟩⟩
private theorem minor310Cell15Weight46Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1263669333/10000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (60541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (60541/60000:ℚ))
  have h0 : (((1263669333/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (60541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight46Corner2 : MinorBoxPowers := ⟨⟨(15552677820407,15561374941082),(15552677820407,15561374941082)⟩,⟨(5979728706114,5983617246335),(5979728706114,5983617246335)⟩,⟨(10287710959573,10288080346850),(10287710959573,10288080346850)⟩,⟨(9738586266891,9739472790772),(9738586266891,9739472790772)⟩,⟨(70197349792713,70229864797537),(70245471712329,70278020451657)⟩⟩
private theorem minor310Cell15Weight46Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1263669333/10000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (60541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (60541/60000:ℚ))
  have h0 : (((1263669333/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (60541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight46Corner3 : MinorBoxPowers := ⟨⟨(15552677820407,15561374941082),(15552677820407,15561374941082)⟩,⟨(15552677820407,15561374941082),(15552677820407,15561374941082)⟩,⟨(10287710959573,10288080346850),(10287710959573,10288080346850)⟩,⟨(13829898400043,13845370195613),(13829898400043,13845370195613)⟩,⟨(109301205183261,109363339952243),(109380185209460,109442383662380)⟩⟩
private theorem minor310Cell15Weight46Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1263669333/10000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (60541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (60541/60000:ℚ))
  have h0 : (((1263669333/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (60541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight46 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(39581/60000:ℚ), (60541/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1263669333/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(39581/60000:ℚ), (60541/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight46Corner0Sound p hp) (minor310Cell15Weight46Corner1Sound p hp) (minor310Cell15Weight46Corner2Sound p hp) (minor310Cell15Weight46Corner3Sound p hp)


private theorem minor310Cell15Weight47First (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (29419/60000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (29419/60000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (29419/60000 : ℝ)
  have h2 : (⟨(29419/60000:ℚ), (29419/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29419/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (262933692977/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (29419/60000:ℚ) (1048740740015,1051734771908)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(267416743539/50000000000:ℚ), (53596988369113/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53483348707800,53596988369113)) (right:=powerIntervalFromScaled (17/10:ℚ) (53483348707800,53596988369113)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(267416743539/50000000000:ℚ), (54648723141021/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7755085562631/1250000000000:ℚ), (63611113736149/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(209748148003/2000000000000:ℚ), (262933692977/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29419/60000:ℚ) (1048740740015,1051734771908)) (right:=powerIntervalFromScaled (29419/60000:ℚ) (1048740740015,1051734771908)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2181380739231/5000000000000:ℚ), (175176943609/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(57661260910823/10000000000000:ℚ), (59248352257687/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (57661260910823/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell15Weight47Second (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((29419/60000 : ℝ)^p+(17/10 : ℝ)^p) (29419/60000 : ℝ) := by
  let v0 : ℝ := (29419/60000 : ℝ)
  have h0 : (⟨(29419/60000:ℚ), (29419/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29419/60000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(209748148003/2000000000000:ℚ), (262933692977/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29419/60000:ℚ) (1048740740015,1051734771908)) (right:=powerIntervalFromScaled (29419/60000:ℚ) (1048740740015,1051734771908)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(267416743539/50000000000:ℚ), (53596988369113/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53483348707800,53596988369113)) (right:=powerIntervalFromScaled (17/10:ℚ) (53483348707800,53596988369113)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10906417889563/2000000000000:ℚ), (54648723141021/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(12651444751893/2000000000000:ℚ), (63611113736149/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2181380739231/5000000000000:ℚ), (175176943609/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(1471945004231/250000000000:ℚ), (59248352257687/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1471945004231/250000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell15Weight47Data : MinorBoxPowers := ⟨⟨(1048740740015,1051734771908),(1048740740015,1051734771908)⟩,⟨(1048740740015,1051734771908),(1048740740015,1051734771908)⟩,⟨(53483348707800,53596988369113),(53483348707800,53596988369113)⟩,⟨(1902959979496,1913840944693),(1902959979496,1913840944693)⟩,⟨(179520599526095,179643832803581),(180171575459155,180295410685791)⟩⟩

private theorem minor310Cell15Weight47 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (29419/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (29419/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(106608431/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (29419/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (29419/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell15Weight47First p hp y hy)
  have boundY : minorWeight p (29419/60000 : ℝ) y (17/10 : ℝ)≤minorWeight p (29419/60000 : ℝ) (29419/60000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (29419/60000 : ℝ) y,minorWeight_swap p (29419/60000 : ℝ) (29419/60000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(29419/60000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell15Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell15Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (29419/60000:ℚ)) (RatInterval.point_contains (29419/60000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell15Weight47Data.range (RatInterval.point (29419/60000:ℚ)) (RatInterval.point (29419/60000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((106608431/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell15Weight48First (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (29419/60000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (29419/60000 : ℝ)
  have h2 : (⟨(29419/60000:ℚ), (29419/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29419/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(267416743539/50000000000:ℚ), (139478373136147/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53483348707800,53596988369113)) (right:=powerIntervalFromScaled (23/10:ℚ) (139014455130589,139478373136147)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(267416743539/50000000000:ℚ), (139478373136149/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7755085562631/1250000000000:ℚ), (81176413165239/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(209748148003/2000000000000:ℚ), (262933692977/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29419/60000:ℚ) (1048740740015,1051734771908)) (right:=powerIntervalFromScaled (29419/60000:ℚ) (1048740740015,1051734771908)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2181380739231/5000000000000:ℚ), (175176943609/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(57661260910823/10000000000000:ℚ), (9874379053251/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (57661260910823/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell15Weight48Second (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((29419/60000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (29419/60000 : ℝ)
  have h0 : (⟨(29419/60000:ℚ), (29419/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29419/60000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(209748148003/2000000000000:ℚ), (262933692977/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29419/60000:ℚ) (1048740740015,1051734771908)) (right:=powerIntervalFromScaled (29419/60000:ℚ) (1048740740015,1051734771908)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(209748148003/2000000000000:ℚ), (105173477191/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1216539258417/10000000000000:ℚ), (153027409313/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(267416743539/50000000000:ℚ), (53596988369113/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53483348707800,53596988369113)) (right:=powerIntervalFromScaled (17/10:ℚ) (53483348707800,53596988369113)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(3476417666007/156250000000:ℚ), (223177859568987/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-22196132031057/1000000000000:ℚ), (-27658313918743/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-27658313918743/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell15Weight48Data : MinorBoxPowers := ⟨⟨(1048740740015,1051734771908),(1048740740015,1051734771908)⟩,⟨(53483348707800,53596988369113),(53483348707800,53596988369113)⟩,⟨(0,2),(0,2)⟩,⟨(8090164864560,8096059096762),(8090164864560,8096059096762)⟩,⟨(173854730249453,173972748304373),(174481200173387,174599792736674)⟩⟩

private theorem minor310Cell15Weight48 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (29419/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (29419/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(465679541/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (29419/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell15Weight48First p hp y hy)
  have boundY : minorWeight p (29419/60000 : ℝ) y (0 : ℝ)≤minorWeight p (29419/60000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (29419/60000 : ℝ) y,minorWeight_swap p (29419/60000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(29419/60000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell15Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell15Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (29419/60000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell15Weight48Data.range (RatInterval.point (29419/60000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((465679541/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell15Weight49Corner0 : MinorBoxPowers := ⟨⟨(3105098622170,3109693087270),(3105098622170,3109693087270)⟩,⟨(3105098622170,3109693087270),(3105098622170,3109693087270)⟩,⟨(47771791097856,47866451755480),(47771791097856,47866451755480)⟩,⟨(4229417015101,4241942404763),(4229417015101,4241942404763)⟩,⟨(170912342250014,171027669184109),(171466252332685,171582084960977)⟩⟩
private theorem minor310Cell15Weight49Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (244156289/10000000000 : ℝ)≤minorWeight p (41459/60000 : ℝ) (41459/60000 : ℝ) (98419/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41459/60000:ℚ))
    (RatInterval.point_contains (41459/60000:ℚ)) (RatInterval.point_contains (98419/60000:ℚ))
  have h0 : (((244156289/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight49Corner0.range
    (RatInterval.point (41459/60000:ℚ)) (RatInterval.point (41459/60000:ℚ))
    (RatInterval.point (98419/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight49Corner1 : MinorBoxPowers := ⟨⟨(3105098622170,3109693087270),(3105098622170,3109693087270)⟩,⟨(47771791097856,47866451755480),(47771791097856,47866451755480)⟩,⟨(47771791097856,47866451755480),(47771791097856,47866451755480)⟩,⟨(11563745182284,11569540057973),(11563745182284,11569540057973)⟩,⟨(471624888230952,472056977988220),(473186721782940,473620614551365)⟩⟩
private theorem minor310Cell15Weight49Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (244156289/10000000000 : ℝ)≤minorWeight p (41459/60000 : ℝ) (98419/60000 : ℝ) (98419/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41459/60000:ℚ))
    (RatInterval.point_contains (98419/60000:ℚ)) (RatInterval.point_contains (98419/60000:ℚ))
  have h0 : (((244156289/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight49Corner1.range
    (RatInterval.point (41459/60000:ℚ)) (RatInterval.point (98419/60000:ℚ))
    (RatInterval.point (98419/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight49Corner2 : MinorBoxPowers := ⟨⟨(47771791097856,47866451755480),(47771791097856,47866451755480)⟩,⟨(3105098622170,3109693087270),(3105098622170,3109693087270)⟩,⟨(47771791097856,47866451755480),(47771791097856,47866451755480)⟩,⟨(11563745182284,11569540057973),(11563745182284,11569540057973)⟩,⟨(471624888230952,472056977988220),(473186721782940,473620614551365)⟩⟩
private theorem minor310Cell15Weight49Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (244156289/10000000000 : ℝ)≤minorWeight p (98419/60000 : ℝ) (41459/60000 : ℝ) (98419/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (98419/60000:ℚ))
    (RatInterval.point_contains (41459/60000:ℚ)) (RatInterval.point_contains (98419/60000:ℚ))
  have h0 : (((244156289/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight49Corner2.range
    (RatInterval.point (98419/60000:ℚ)) (RatInterval.point (41459/60000:ℚ))
    (RatInterval.point (98419/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight49Corner3 : MinorBoxPowers := ⟨⟨(47771791097856,47866451755480),(47771791097856,47866451755480)⟩,⟨(47771791097856,47866451755480),(47771791097856,47866451755480)⟩,⟨(47771791097856,47866451755480),(47771791097856,47866451755480)⟩,⟨(31523342346827,31648394252698),(31523342346827,31648394252698)⟩,⟨(884443555878854,885386142731690),(887396033535444,888342470495198)⟩⟩
private theorem minor310Cell15Weight49Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (244156289/10000000000 : ℝ)≤minorWeight p (98419/60000 : ℝ) (98419/60000 : ℝ) (98419/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (98419/60000:ℚ))
    (RatInterval.point_contains (98419/60000:ℚ)) (RatInterval.point_contains (98419/60000:ℚ))
  have h0 : (((244156289/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight49Corner3.range
    (RatInterval.point (98419/60000:ℚ)) (RatInterval.point (98419/60000:ℚ))
    (RatInterval.point (98419/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight49 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41459/60000:ℚ), (98419/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41459/60000:ℚ), (98419/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41459/60000:ℚ), (98419/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (244156289/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41459/60000:ℚ), (98419/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight49Corner0Sound p hp) (minor310Cell15Weight49Corner1Sound p hp) (minor310Cell15Weight49Corner2Sound p hp) (minor310Cell15Weight49Corner3Sound p hp)


private def minor310Cell15Weight50Corner0 : MinorBoxPowers := ⟨⟨(2472948857861,2477320782752),(2472948857861,2477320782752)⟩,⟨(5652180318068,5656258673715),(5652180318068,5656258673715)⟩,⟨(16202794509849,16212695567305),(16202794509849,16212695567305)⟩,⟨(4848570702225,4860647180220),(4848570702225,4860647180220)⟩,⟨(44670925344465,44686816657566),(44727669891010,44743594888415)⟩⟩
private theorem minor310Cell15Weight50Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (870621529/10000000000 : ℝ)≤minorWeight p (38581/60000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (38581/60000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((870621529/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight50Corner0.range
    (RatInterval.point (38581/60000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight50Corner1 : MinorBoxPowers := ⟨⟨(2472948857861,2477320782752),(2472948857861,2477320782752)⟩,⟨(16202794509849,16212695567305),(16202794509849,16212695567305)⟩,⟨(16202794509849,16212695567305),(16202794509849,16212695567305)⟩,⟨(7144536389281,7152796344884),(7144536389281,7152796344884)⟩,⟨(81925836864524,81966793845138),(82021454776087,82062482305591)⟩⟩
private theorem minor310Cell15Weight50Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (870621529/10000000000 : ℝ)≤minorWeight p (38581/60000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (38581/60000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((870621529/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight50Corner1.range
    (RatInterval.point (38581/60000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight50Corner2 : MinorBoxPowers := ⟨⟨(10834329101834,10835428151061),(10834329101834,10835428151061)⟩,⟨(5652180318068,5656258673715),(5652180318068,5656258673715)⟩,⟨(16202794509849,16212695567305),(16202794509849,16212695567305)⟩,⟨(8349539757559,8354716890855),(8349539757559,8354716890855)⟩,⟨(73455571274444,73490387806946),(73512623045339,73547480188524)⟩⟩
private theorem minor310Cell15Weight50Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (870621529/10000000000 : ℝ)≤minorWeight p (61541/60000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (61541/60000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((870621529/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight50Corner2.range
    (RatInterval.point (61541/60000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight50Corner3 : MinorBoxPowers := ⟨⟨(10834329101834,10835428151061),(10834329101834,10835428151061)⟩,⟨(16202794509849,16212695567305),(16202794509849,16212695567305)⟩,⟨(16202794509849,16212695567305),(16202794509849,16212695567305)⟩,⟨(12294574410300,12303335208514),(12294574410300,12303335208514)⟩,⟨(117636024414587,117704952807646),(117731770767306,117800778037944)⟩⟩
private theorem minor310Cell15Weight50Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (870621529/10000000000 : ℝ)≤minorWeight p (61541/60000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (61541/60000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((870621529/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight50Corner3.range
    (RatInterval.point (61541/60000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight50 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(38581/60000:ℚ), (61541/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (870621529/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight50Corner0Sound p hp) (minor310Cell15Weight50Corner1Sound p hp) (minor310Cell15Weight50Corner2Sound p hp) (minor310Cell15Weight50Corner3Sound p hp)


private def minor310Cell15Weight51Corner0 : MinorBoxPowers := ⟨⟨(5652180318068,5656258673715),(5652180318068,5656258673715)⟩,⟨(5652180318068,5656258673715),(5652180318068,5656258673715)⟩,⟨(10834329101834,10835428151061),(10834329101834,10835428151061)⟩,⟨(6571826887921,6581314170854),(6571826887921,6581314170854)⟩,⟨(38113474225733,38125594431461),(38140304513592,38152439631547)⟩⟩
private theorem minor310Cell15Weight51Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (151230017/1250000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (61541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (61541/60000:ℚ))
  have h0 : (((151230017/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (61541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight51Corner1 : MinorBoxPowers := ⟨⟨(5652180318068,5656258673715),(5652180318068,5656258673715)⟩,⟨(16202794509849,16212695567305),(16202794509849,16212695567305)⟩,⟨(10834329101834,10835428151061),(10834329101834,10835428151061)⟩,⟨(9683813896592,9684883144240),(9683813896592,9684883144240)⟩,⟨(73455571274444,73490387806946),(73512623045339,73547480188524)⟩⟩
private theorem minor310Cell15Weight51Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (151230017/1250000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (61541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (61541/60000:ℚ))
  have h0 : (((151230017/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (61541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight51Corner2 : MinorBoxPowers := ⟨⟨(16202794509849,16212695567305),(16202794509849,16212695567305)⟩,⟨(5652180318068,5656258673715),(5652180318068,5656258673715)⟩,⟨(10834329101834,10835428151061),(10834329101834,10835428151061)⟩,⟨(9683813896592,9684883144240),(9683813896592,9684883144240)⟩,⟨(73455571274444,73490387806946),(73512623045339,73547480188524)⟩⟩
private theorem minor310Cell15Weight51Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (151230017/1250000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (61541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (61541/60000:ℚ))
  have h0 : (((151230017/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (61541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight51Corner3 : MinorBoxPowers := ⟨⟨(16202794509849,16212695567305),(16202794509849,16212695567305)⟩,⟨(16202794509849,16212695567305),(16202794509849,16212695567305)⟩,⟨(10834329101834,10835428151061),(10834329101834,10835428151061)⟩,⟨(14252010933160,14269434235433),(14252010933160,14269434235433)⟩,⟨(117636024414587,117704952807646),(117731770767306,117800778037944)⟩⟩
private theorem minor310Cell15Weight51Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (151230017/1250000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (61541/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (61541/60000:ℚ))
  have h0 : (((151230017/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (61541/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight51 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(38581/60000:ℚ), (61541/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (151230017/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(38581/60000:ℚ), (61541/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight51Corner0Sound p hp) (minor310Cell15Weight51Corner1Sound p hp) (minor310Cell15Weight51Corner2Sound p hp) (minor310Cell15Weight51Corner3Sound p hp)


private theorem minor310Cell15Weight52First (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (31319/60000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (31319/60000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (31319/60000 : ℝ)
  have h2 : (⟨(31319/60000:ℚ), (31319/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (31319/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (640862670857/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (31319/60000:ℚ) (1278396572614,1281725341714)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(25278660262999/5000000000000:ℚ), (10132226984073/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50557320525998,50661134920365)) (right:=powerIntervalFromScaled (167/100:ℚ) (50557320525998,50661134920365)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(25278660262999/5000000000000:ℚ), (51942860262079/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(58646491810157/10000000000000:ℚ), (3023074467253/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(639198286307/5000000000000:ℚ), (640862670857/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31319/60000:ℚ) (1278396572614,1281725341714)) (right:=powerIntervalFromScaled (31319/60000:ℚ) (1278396572614,1281725341714)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2659064871037/5000000000000:ℚ), (2668552161449/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(53309387487259/10000000000000:ℚ), (27571679801493/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (53309387487259/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell15Weight52Second (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((31319/60000 : ℝ)^p+(167/100 : ℝ)^p) (31319/60000 : ℝ) := by
  let v0 : ℝ := (31319/60000 : ℝ)
  have h0 : (⟨(31319/60000:ℚ), (31319/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (31319/60000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(639198286307/5000000000000:ℚ), (640862670857/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31319/60000:ℚ) (1278396572614,1281725341714)) (right:=powerIntervalFromScaled (31319/60000:ℚ) (1278396572614,1281725341714)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(25278660262999/5000000000000:ℚ), (10132226984073/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50557320525998,50661134920365)) (right:=powerIntervalFromScaled (167/100:ℚ) (50557320525998,50661134920365)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(12958929274653/2500000000000:ℚ), (51942860262079/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(60129431834389/10000000000000:ℚ), (3023074467253/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2659064871037/5000000000000:ℚ), (2668552161449/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(54792327511491/10000000000000:ℚ), (27571679801493/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (54792327511491/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell15Weight52Data : MinorBoxPowers := ⟨⟨(1278396572614,1281725341714),(1278396572614,1281725341714)⟩,⟨(1278396572614,1281725341714),(1278396572614,1281725341714)⟩,⟨(50557320525998,50661134920365),(50557320525998,50661134920365)⟩,⟨(2201428829323,2212908191878),(2201428829323,2212908191878)⟩,⟨(166311798993119,166422942477217),(166894570305916,167006242069105)⟩⟩

private theorem minor310Cell15Weight52 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (31319/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (31319/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(133057799/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (31319/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (31319/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell15Weight52First p hp y hy)
  have boundY : minorWeight p (31319/60000 : ℝ) y (167/100 : ℝ)≤minorWeight p (31319/60000 : ℝ) (31319/60000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (31319/60000 : ℝ) y,minorWeight_swap p (31319/60000 : ℝ) (31319/60000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(31319/60000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell15Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell15Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (31319/60000:ℚ)) (RatInterval.point_contains (31319/60000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell15Weight52Data.range (RatInterval.point (31319/60000:ℚ)) (RatInterval.point (31319/60000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((133057799/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell15Weight53First (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (31319/60000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (31319/60000 : ℝ)
  have h2 : (⟨(31319/60000:ℚ), (31319/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (31319/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(25278660262999/5000000000000:ℚ), (145316233972971/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50557320525998,50661134920365)) (right:=powerIntervalFromScaled (233/100:ℚ) (144825391253462,145316233972971)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(25278660262999/5000000000000:ℚ), (145316233972973/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(58646491810157/10000000000000:ℚ), (169148096344541/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(639198286307/5000000000000:ℚ), (640862670857/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31319/60000:ℚ) (1278396572614,1281725341714)) (right:=powerIntervalFromScaled (31319/60000:ℚ) (1278396572614,1281725341714)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2659064871037/5000000000000:ℚ), (2668552161449/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(53309387487259/10000000000000:ℚ), (163829966602467/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (53309387487259/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell15Weight53Second (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((31319/60000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (31319/60000 : ℝ)
  have h0 : (⟨(31319/60000:ℚ), (31319/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (31319/60000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(639198286307/5000000000000:ℚ), (640862670857/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31319/60000:ℚ) (1278396572614,1281725341714)) (right:=powerIntervalFromScaled (31319/60000:ℚ) (1278396572614,1281725341714)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(639198286307/5000000000000:ℚ), (320431335429/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(185367503029/1250000000000:ℚ), (745964148879/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(25278660262999/5000000000000:ℚ), (10132226984073/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50557320525998,50661134920365)) (right:=powerIntervalFromScaled (167/100:ℚ) (50557320525998,50661134920365)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(210318453388151/10000000000000:ℚ), (527382414521/25000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-26183753223021/1250000000000:ℚ), (-208826525090393/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-208826525090393/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell15Weight53Data : MinorBoxPowers := ⟨⟨(1278396572614,1281725341714),(1278396572614,1281725341714)⟩,⟨(50557320525998,50661134920365),(50557320525998,50661134920365)⟩,⟨(0,2),(0,2)⟩,⟨(8523035496942,8527717496977),(8523035496942,8527717496977)⟩,⟨(159628256097785,159733376146643),(160184130017472,160289748538644)⟩⟩

private theorem minor310Cell15Weight53 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (31319/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (31319/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(534223559/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (31319/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell15Weight53First p hp y hy)
  have boundY : minorWeight p (31319/60000 : ℝ) y (0 : ℝ)≤minorWeight p (31319/60000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (31319/60000 : ℝ) y,minorWeight_swap p (31319/60000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(31319/60000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell15Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell15Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (31319/60000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell15Weight53Data.range (RatInterval.point (31319/60000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((534223559/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell15Weight54Corner0 : MinorBoxPowers := ⟨⟨(2488802259350,2493182069663),(2488802259350,2493182069663)⟩,⟨(2488802259350,2493182069663),(2488802259350,2493182069663)⟩,⟨(52199951876125,52309256329111),(52199951876125,52309256329111)⟩,⟨(3594043446985,3606704219246),(3594043446985,3606704219246)⟩,⟨(188288081463513,188419468257756),(188943088349718,189075088237962)⟩⟩
private theorem minor310Cell15Weight54Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (190085509/10000000000 : ℝ)≤minorWeight p (38659/60000 : ℝ) (38659/60000 : ℝ) (101219/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (38659/60000:ℚ))
    (RatInterval.point_contains (38659/60000:ℚ)) (RatInterval.point_contains (101219/60000:ℚ))
  have h0 : (((190085509/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight54Corner0.range
    (RatInterval.point (38659/60000:ℚ)) (RatInterval.point (38659/60000:ℚ))
    (RatInterval.point (101219/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight54Corner1 : MinorBoxPowers := ⟨⟨(2488802259350,2493182069663),(2488802259350,2493182069663)⟩,⟨(52199951876125,52309256329111),(52199951876125,52309256329111)⟩,⟨(52199951876125,52309256329111),(52199951876125,52309256329111)⟩,⟨(11015489038053,11019163403078),(11015489038053,11019163403078)⟩,⟨(539824142813129,540336056643651),(541721448871991,542235614000670)⟩⟩
private theorem minor310Cell15Weight54Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (190085509/10000000000 : ℝ)≤minorWeight p (38659/60000 : ℝ) (101219/60000 : ℝ) (101219/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (38659/60000:ℚ))
    (RatInterval.point_contains (101219/60000:ℚ)) (RatInterval.point_contains (101219/60000:ℚ))
  have h0 : (((190085509/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight54Corner1.range
    (RatInterval.point (38659/60000:ℚ)) (RatInterval.point (101219/60000:ℚ))
    (RatInterval.point (101219/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight54Corner2 : MinorBoxPowers := ⟨⟨(52199951876125,52309256329111),(52199951876125,52309256329111)⟩,⟨(2488802259350,2493182069663),(2488802259350,2493182069663)⟩,⟨(52199951876125,52309256329111),(52199951876125,52309256329111)⟩,⟨(11015489038053,11019163403078),(11015489038053,11019163403078)⟩,⟨(539824142813129,540336056643651),(541721448871991,542235614000670)⟩⟩
private theorem minor310Cell15Weight54Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (190085509/10000000000 : ℝ)≤minorWeight p (101219/60000 : ℝ) (38659/60000 : ℝ) (101219/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (101219/60000:ℚ))
    (RatInterval.point_contains (38659/60000:ℚ)) (RatInterval.point_contains (101219/60000:ℚ))
  have h0 : (((190085509/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight54Corner2.range
    (RatInterval.point (101219/60000:ℚ)) (RatInterval.point (38659/60000:ℚ))
    (RatInterval.point (101219/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight54Corner3 : MinorBoxPowers := ⟨⟨(52199951876125,52309256329111),(52199951876125,52309256329111)⟩,⟨(52199951876125,52309256329111),(52199951876125,52309256329111)⟩,⟨(52199951876125,52309256329111),(52199951876125,52309256329111)⟩,⟨(33643179859348,33784222114929),(33643179859348,33784222114929)⟩,⟨(1026796037158489,1027926789253708),(1030418359645252,1031553964058348)⟩⟩
private theorem minor310Cell15Weight54Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (190085509/10000000000 : ℝ)≤minorWeight p (101219/60000 : ℝ) (101219/60000 : ℝ) (101219/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (101219/60000:ℚ))
    (RatInterval.point_contains (101219/60000:ℚ)) (RatInterval.point_contains (101219/60000:ℚ))
  have h0 : (((190085509/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight54Corner3.range
    (RatInterval.point (101219/60000:ℚ)) (RatInterval.point (101219/60000:ℚ))
    (RatInterval.point (101219/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight54 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(38659/60000:ℚ), (101219/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(38659/60000:ℚ), (101219/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(38659/60000:ℚ), (101219/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (190085509/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(38659/60000:ℚ), (101219/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight54Corner0Sound p hp) (minor310Cell15Weight54Corner1Sound p hp) (minor310Cell15Weight54Corner2Sound p hp) (minor310Cell15Weight54Corner3Sound p hp)


private def minor310Cell15Weight55Corner0 : MinorBoxPowers := ⟨⟨(2275774603924,2280037439188),(2275774603924,2280037439188)⟩,⟨(5337120753765,5341359062233),(5337120753765,5341359062233)⟩,⟨(16871245423535,16882418860711),(16871245423535,16882418860711)⟩,⟨(4604414441000,4616702436862),(4604414441000,4616702436862)⟩,⟨(45154902027170,45171081183244),(45216005982359,45232221567705)⟩⟩
private theorem minor310Cell15Weight55Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (811843311/10000000000 : ℝ)≤minorWeight p (12527/20000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (12527/20000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((811843311/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight55Corner0.range
    (RatInterval.point (12527/20000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight55Corner1 : MinorBoxPowers := ⟨⟨(2275774603924,2280037439188),(2275774603924,2280037439188)⟩,⟨(16871245423535,16882418860711),(16871245423535,16882418860711)⟩,⟨(16871245423535,16882418860711),(16871245423535,16882418860711)⟩,⟨(7033406843659,7041917671141),(7033406843659,7041917671141)⟩,⟨(86483006798339,86527355120042),(86590599374470,86635028466312)⟩⟩
private theorem minor310Cell15Weight55Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (811843311/10000000000 : ℝ)≤minorWeight p (12527/20000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (12527/20000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((811843311/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight55Corner1.range
    (RatInterval.point (12527/20000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight55Corner2 : MinorBoxPowers := ⟨⟨(11400473345166,11402364967361),(11400473345166,11402364967361)⟩,⟨(5337120753765,5341359062233),(5337120753765,5341359062233)⟩,⟨(16871245423535,16882418860711),(16871245423535,16882418860711)⟩,⟨(8330040645635,8335272659226),(8330040645635,8335272659226)⟩,⟨(76967577871839,77004913656861),(77034302459739,77071686482549)⟩⟩
private theorem minor310Cell15Weight55Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (811843311/10000000000 : ℝ)≤minorWeight p (20847/20000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (20847/20000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((811843311/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight55Corner2.range
    (RatInterval.point (20847/20000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight55Corner3 : MinorBoxPowers := ⟨⟨(11400473345166,11402364967361),(11400473345166,11402364967361)⟩,⟨(16871245423535,16882418860711),(16871245423535,16882418860711)⟩,⟨(16871245423535,16882418860711),(16871245423535,16882418860711)⟩,⟨(12713902322164,12724433396627),(12713902322164,12724433396627)⟩,⟨(126482775723080,126559068579024),(126597129688039,126673518724168)⟩⟩
private theorem minor310Cell15Weight55Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (811843311/10000000000 : ℝ)≤minorWeight p (20847/20000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (20847/20000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((811843311/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight55Corner3.range
    (RatInterval.point (20847/20000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight55 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(12527/20000:ℚ), (20847/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (811843311/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight55Corner0Sound p hp) (minor310Cell15Weight55Corner1Sound p hp) (minor310Cell15Weight55Corner2Sound p hp) (minor310Cell15Weight55Corner3Sound p hp)


private def minor310Cell15Weight56Corner0 : MinorBoxPowers := ⟨⟨(5337120753765,5341359062233),(5337120753765,5341359062233)⟩,⟨(5337120753765,5341359062233),(5337120753765,5341359062233)⟩,⟨(11400473345166,11402364967361),(11400473345166,11402364967361)⟩,⟨(6300262553228,6310272841476),(6300262553228,6310272841476)⟩,⟨(37928235653505,37940253026667),(37958231892128,37970265902709)⟩⟩
private theorem minor310Cell15Weight56Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1158991957/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (20847/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (20847/20000:ℚ))
  have h0 : (((1158991957/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (20847/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight56Corner1 : MinorBoxPowers := ⟨⟨(5337120753765,5341359062233),(5337120753765,5341359062233)⟩,⟨(16871245423535,16882418860711),(16871245423535,16882418860711)⟩,⟨(11400473345166,11402364967361),(11400473345166,11402364967361)⟩,⟨(9623875158617,9625143149211),(9623875158617,9625143149211)⟩,⟨(76967577871839,77004913656861),(77034302459739,77071686482549)⟩⟩
private theorem minor310Cell15Weight56Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1158991957/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (20847/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (20847/20000:ℚ))
  have h0 : (((1158991957/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (20847/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight56Corner2 : MinorBoxPowers := ⟨⟨(16871245423535,16882418860711),(16871245423535,16882418860711)⟩,⟨(5337120753765,5341359062233),(5337120753765,5341359062233)⟩,⟨(11400473345166,11402364967361),(11400473345166,11402364967361)⟩,⟨(9623875158617,9625143149211),(9623875158617,9625143149211)⟩,⟨(76967577871839,77004913656861),(77034302459739,77071686482549)⟩⟩
private theorem minor310Cell15Weight56Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1158991957/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (20847/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (20847/20000:ℚ))
  have h0 : (((1158991957/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (20847/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight56Corner3 : MinorBoxPowers := ⟨⟨(16871245423535,16882418860711),(16871245423535,16882418860711)⟩,⟨(16871245423535,16882418860711),(16871245423535,16882418860711)⟩,⟨(11400473345166,11402364967361),(11400473345166,11402364967361)⟩,⟨(14681358947565,14700811638589),(14681358947565,14700811638589)⟩,⟨(126482775723080,126559068579024),(126597129688039,126673518724168)⟩⟩
private theorem minor310Cell15Weight56Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (1158991957/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (20847/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (20847/20000:ℚ))
  have h0 : (((1158991957/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (20847/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight56 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(12527/20000:ℚ), (20847/20000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1158991957/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(12527/20000:ℚ), (20847/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight56Corner0Sound p hp) (minor310Cell15Weight56Corner1Sound p hp) (minor310Cell15Weight56Corner2Sound p hp) (minor310Cell15Weight56Corner3Sound p hp)


private theorem minor310Cell15Weight57First (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (11073/20000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (11073/20000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (11073/20000 : ℝ)
  have h2 : (⟨(11073/20000:ℚ), (11073/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11073/20000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (192989452673/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (11073/20000:ℚ) (1540268744324,1543915621384)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(47742654240449/10000000000000:ℚ), (1913488808759/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47742654240449,47837220218975)) (right:=powerIntervalFromScaled (41/25:ℚ) (47742654240449,47837220218975)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(47742654240449/10000000000000:ℚ), (49381135840359/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(1384536972973/250000000000:ℚ), (28739821059089/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(385067186081/2500000000000:ℚ), (192989452673/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11073/20000:ℚ) (1540268744324,1543915621384)) (right:=powerIntervalFromScaled (11073/20000:ℚ) (1540268744324,1543915621384)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6407517976387/10000000000000:ℚ), (6428864647443/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(48952614271477/10000000000000:ℚ), (51072124141791/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (48952614271477/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell15Weight57Second (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((11073/20000 : ℝ)^p+(41/25 : ℝ)^p) (11073/20000 : ℝ) := by
  let v0 : ℝ := (11073/20000 : ℝ)
  have h0 : (⟨(11073/20000:ℚ), (11073/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11073/20000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(385067186081/2500000000000:ℚ), (192989452673/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11073/20000:ℚ) (1540268744324,1543915621384)) (right:=powerIntervalFromScaled (11073/20000:ℚ) (1540268744324,1543915621384)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(47742654240449/10000000000000:ℚ), (1913488808759/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47742654240449,47837220218975)) (right:=powerIntervalFromScaled (41/25:ℚ) (47742654240449,47837220218975)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(49282922984773/10000000000000:ℚ), (49381135840359/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(893252979099/156250000000:ℚ), (28739821059089/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(6407517976387/10000000000000:ℚ), (6428864647443/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(50739326014893/10000000000000:ℚ), (51072124141791/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (50739326014893/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell15Weight57Data : MinorBoxPowers := ⟨⟨(1540268744324,1543915621384),(1540268744324,1543915621384)⟩,⟨(1540268744324,1543915621384),(1540268744324,1543915621384)⟩,⟨(47742654240449,47837220218975),(47742654240449,47837220218975)⟩,⟨(2524944219920,2536914938945),(2524944219920,2536914938945)⟩,⟨(154413956076726,154514422910614),(154935329649191,155036259892752)⟩⟩

private theorem minor310Cell15Weight57 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (11073/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (11073/20000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(164293113/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (11073/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (11073/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell15Weight57First p hp y hy)
  have boundY : minorWeight p (11073/20000 : ℝ) y (41/25 : ℝ)≤minorWeight p (11073/20000 : ℝ) (11073/20000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (11073/20000 : ℝ) y,minorWeight_swap p (11073/20000 : ℝ) (11073/20000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(11073/20000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell15Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell15Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (11073/20000:ℚ)) (RatInterval.point_contains (11073/20000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell15Weight57Data.range (RatInterval.point (11073/20000:ℚ)) (RatInterval.point (11073/20000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((164293113/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell15Weight58First (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (11073/20000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (11073/20000 : ℝ)
  have h2 : (⟨(11073/20000:ℚ), (11073/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11073/20000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(47742654240449/10000000000000:ℚ), (18914880001047/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47742654240449,47837220218975)) (right:=powerIntervalFromScaled (59/25:ℚ) (150800204119812,151319040008376)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(47742654240449/10000000000000:ℚ), (75659520004189/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(1384536972973/250000000000:ℚ), (22016920321219/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(385067186081/2500000000000:ℚ), (192989452673/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11073/20000:ℚ) (1540268744324,1543915621384)) (right:=powerIntervalFromScaled (11073/20000:ℚ) (1540268744324,1543915621384)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6407517976387/10000000000000:ℚ), (6428864647443/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(48952614271477/10000000000000:ℚ), (33945568918673/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (48952614271477/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell15Weight58Second (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((11073/20000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (11073/20000 : ℝ)
  have h0 : (⟨(11073/20000:ℚ), (11073/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11073/20000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(29/25:ℚ), (291/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(104/25:ℚ), (1041/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(385067186081/2500000000000:ℚ), (192989452673/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11073/20000:ℚ) (1540268744324,1543915621384)) (right:=powerIntervalFromScaled (11073/20000:ℚ) (1540268744324,1543915621384)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(385067186081/2500000000000:ℚ), (771957810693/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(357342348683/2000000000000:ℚ), (898558891647/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(47742654240449/10000000000000:ℚ), (1913488808759/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47742654240449,47837220218975)) (right:=powerIntervalFromScaled (41/25:ℚ) (47742654240449,47837220218975)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(198609441640267/10000000000000:ℚ), (49798546247953/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-197407473248397/10000000000000:ℚ), (-196812323856973/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-196812323856973/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell15Weight58Data : MinorBoxPowers := ⟨⟨(1540268744324,1543915621384),(1540268744324,1543915621384)⟩,⟨(47742654240449,47837220218975),(47742654240449,47837220218975)⟩,⟨(0,2),(0,2)⟩,⟨(8937254665914,8940706053353),(8937254665914,8940706053353)⟩,⟨(146617286034740,146710873748230),(147109526417745,147203545579569)⟩⟩

private theorem minor310Cell15Weight58 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (11073/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (11073/20000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(304899453/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (11073/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell15Weight58First p hp y hy)
  have boundY : minorWeight p (11073/20000 : ℝ) y (0 : ℝ)≤minorWeight p (11073/20000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (11073/20000 : ℝ) y,minorWeight_swap p (11073/20000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(11073/20000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell15Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell15Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (11073/20000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell15Weight58Data.range (RatInterval.point (11073/20000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((304899453/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell15Weight59Corner0 : MinorBoxPowers := ⟨⟨(1961905420239,1965949144937),(1961905420239,1965949144937)⟩,⟨(1961905420239,1965949144937),(1961905420239,1965949144937)⟩,⟨(56900764256943,57026135977974),(56900764256943,57026135977974)⟩,⟨(3016952264934,3029401689669),(3016952264934,3029401689669)⟩,⟨(208944948108036,209095921606636),(209717364077647,209869079712117)⟩⟩
private theorem minor310Cell15Weight59Corner0Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (71877007/5000000000 : ℝ)≤minorWeight p (11953/20000 : ℝ) (11953/20000 : ℝ) (34673/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (11953/20000:ℚ))
    (RatInterval.point_contains (11953/20000:ℚ)) (RatInterval.point_contains (34673/20000:ℚ))
  have h0 : (((71877007/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight59Corner0.range
    (RatInterval.point (11953/20000:ℚ)) (RatInterval.point (11953/20000:ℚ))
    (RatInterval.point (34673/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight59Corner1 : MinorBoxPowers := ⟨⟨(1961905420239,1965949144937),(1961905420239,1965949144937)⟩,⟨(56900764256943,57026135977974),(56900764256943,57026135977974)⟩,⟨(56900764256943,57026135977974),(56900764256943,57026135977974)⟩,⟨(10420143105642,10421621996939),(10420143105642,10421621996939)⟩,⟨(617404191779579,618009394840964),(619693618550528,620301611386846)⟩⟩
private theorem minor310Cell15Weight59Corner1Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (71877007/5000000000 : ℝ)≤minorWeight p (11953/20000 : ℝ) (34673/20000 : ℝ) (34673/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (11953/20000:ℚ))
    (RatInterval.point_contains (34673/20000:ℚ)) (RatInterval.point_contains (34673/20000:ℚ))
  have h0 : (((71877007/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight59Corner1.range
    (RatInterval.point (11953/20000:ℚ)) (RatInterval.point (34673/20000:ℚ))
    (RatInterval.point (34673/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight59Corner2 : MinorBoxPowers := ⟨⟨(56900764256943,57026135977974),(56900764256943,57026135977974)⟩,⟨(1961905420239,1965949144937),(1961905420239,1965949144937)⟩,⟨(56900764256943,57026135977974),(56900764256943,57026135977974)⟩,⟨(10420143105642,10421621996939),(10420143105642,10421621996939)⟩,⟨(617404191779579,618009394840964),(619693618550528,620301611386846)⟩⟩
private theorem minor310Cell15Weight59Corner2Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (71877007/5000000000 : ℝ)≤minorWeight p (34673/20000 : ℝ) (11953/20000 : ℝ) (34673/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (34673/20000:ℚ))
    (RatInterval.point_contains (11953/20000:ℚ)) (RatInterval.point_contains (34673/20000:ℚ))
  have h0 : (((71877007/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight59Corner2.range
    (RatInterval.point (34673/20000:ℚ)) (RatInterval.point (11953/20000:ℚ))
    (RatInterval.point (34673/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell15Weight59Corner3 : MinorBoxPowers := ⟨⟨(56900764256943,57026135977974),(56900764256943,57026135977974)⟩,⟨(56900764256943,57026135977974),(56900764256943,57026135977974)⟩,⟨(56900764256943,57026135977974),(56900764256943,57026135977974)⟩,⟨(35841857061219,35999974646392),(35841857061219,35999974646392)⟩,⟨(1187215466902928,1188563880918296),(1191622663518400,1192977133575144)⟩⟩
private theorem minor310Cell15Weight59Corner3Sound (p : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p) :
    (71877007/5000000000 : ℝ)≤minorWeight p (34673/20000 : ℝ) (34673/20000 : ℝ) (34673/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell15Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (34673/20000:ℚ))
    (RatInterval.point_contains (34673/20000:ℚ)) (RatInterval.point_contains (34673/20000:ℚ))
  have h0 : (((71877007/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell15Weight59Corner3.range
    (RatInterval.point (34673/20000:ℚ)) (RatInterval.point (34673/20000:ℚ))
    (RatInterval.point (34673/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell15Weight59 (p x y z : ℝ) (hp : (⟨(79/25:ℚ), (791/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(11953/20000:ℚ), (34673/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(11953/20000:ℚ), (34673/20000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(11953/20000:ℚ), (34673/20000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (71877007/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(79/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(11953/20000:ℚ), (34673/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell15Weight59Corner0Sound p hp) (minor310Cell15Weight59Corner1Sound p hp) (minor310Cell15Weight59Corner2Sound p hp) (minor310Cell15Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((48581/60000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((51541/60000 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (158234817/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((48581/60000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((51541/60000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (481354191/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((7559/60000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((12319/60000 : ℚ) : ℝ))) (hy : (((7559/60000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((12319/60000 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(687257/1000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((7559/60000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((12319/60000 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((7559/60000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((12319/60000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(7559/60000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(47392319/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((66659/60000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((73219/60000 : ℚ) : ℝ))) (hy : (((66659/60000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((73219/60000 : ℚ) : ℝ))) (hz : (((66659/60000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((73219/60000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (86386313/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((47581/60000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((52541/60000 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (301096527/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((47581/60000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((52541/60000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1832158389/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((5659/60000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((14219/60000 : ℚ) : ℝ))) (hy : (((5659/60000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((14219/60000 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(5191817/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((5659/60000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((14219/60000 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((5659/60000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((14219/60000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(5659/60000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(59619763/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((63859/60000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((76019/60000 : ℚ) : ℝ))) (hy : (((63859/60000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((76019/60000 : ℚ) : ℝ))) (hz : (((63859/60000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((76019/60000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (30865937/400000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((15527/20000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((17847/20000 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (35717539/250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((15527/20000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((17847/20000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1744747253/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((1253/20000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((5373/20000 : ℚ) : ℝ))) (hy : (((1253/20000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((5373/20000 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(3010887/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((1253/20000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((5373/20000 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((1253/20000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((5373/20000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(1253/20000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(146982609/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((20353/20000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((26273/20000 : ℚ) : ℝ))) (hy : (((20353/20000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((26273/20000 : ℚ) : ℝ))) (hz : (((20353/20000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((26273/20000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (86512231/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((45581/60000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((54541/60000 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (2705141/20000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((45581/60000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((54541/60000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1662737719/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((1859/60000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((18019/60000 : ℚ) : ℝ))) (hy : (((1859/60000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((18019/60000 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(21137539/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((1859/60000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((18019/60000 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((1859/60000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((18019/60000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(1859/60000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(178355061/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((58259/60000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((81619/60000 : ℚ) : ℝ))) (hy : (((58259/60000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((81619/60000 : ℚ) : ℝ))) (hz : (((58259/60000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((81619/60000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (623110643/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((44581/60000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((55541/60000 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1277582747/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((44581/60000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((55541/60000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (158572383/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((19919/60000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((19919/60000 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(14462477/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((19919/60000 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((19919/60000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(213733117/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((55459/60000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((84419/60000 : ℚ) : ℝ))) (hy : (((55459/60000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((84419/60000 : ℚ) : ℝ))) (hz : (((55459/60000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((84419/60000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (555207069/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((14527/20000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((18847/20000 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (301039923/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((14527/20000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((18847/20000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1513335297/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((7273/20000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((7273/20000 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(19375463/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((7273/20000 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((7273/20000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(126762369/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((17553/20000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((29073/20000 : ℚ) : ℝ))) (hy : (((17553/20000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((29073/20000 : ℚ) : ℝ))) (hz : (((17553/20000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((29073/20000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (478188871/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((42581/60000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((57541/60000 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (113265307/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((42581/60000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((57541/60000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (144523393/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23719/60000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23719/60000 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(50993299/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23719/60000 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23719/60000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(149080719/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((49859/60000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((90019/60000 : ℚ) : ℝ))) (hy : (((49859/60000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((90019/60000 : ℚ) : ℝ))) (hz : (((49859/60000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((90019/60000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (408427639/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((41581/60000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((58541/60000 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1063348663/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((41581/60000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((58541/60000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (172638809/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((25619/60000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((25619/60000 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(33036319/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((25619/60000 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((25619/60000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(17404671/500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((47059/60000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((92819/60000 : ℚ) : ℝ))) (hy : (((47059/60000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((92819/60000 : ℚ) : ℝ))) (hz : (((47059/60000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((92819/60000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (86573059/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((13527/20000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((19847/20000 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (249117763/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((13527/20000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((19847/20000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (66034089/500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((9173/20000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((9173/20000 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(16889609/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((9173/20000 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((9173/20000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(80756143/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((14753/20000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((31873/20000 : ℚ) : ℝ))) (hy : (((14753/20000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((31873/20000 : ℚ) : ℝ))) (hz : (((14753/20000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((31873/20000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (291673799/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((39581/60000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((60541/60000 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (932189053/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((39581/60000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((60541/60000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1263669333/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((29419/60000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((29419/60000 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(106608431/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((29419/60000 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((29419/60000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(465679541/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((41459/60000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((98419/60000 : ℚ) : ℝ))) (hy : (((41459/60000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((98419/60000 : ℚ) : ℝ))) (hz : (((41459/60000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((98419/60000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (244156289/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((38581/60000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((61541/60000 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (870621529/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((38581/60000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((61541/60000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (151230017/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((31319/60000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((31319/60000 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(133057799/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((31319/60000 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((31319/60000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(534223559/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((38659/60000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((101219/60000 : ℚ) : ℝ))) (hy : (((38659/60000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((101219/60000 : ℚ) : ℝ))) (hz : (((38659/60000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((101219/60000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (190085509/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((12527/20000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((20847/20000 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (811843311/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((12527/20000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((20847/20000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1158991957/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((11073/20000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((11073/20000 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(164293113/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((11073/20000 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((11073/20000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(304899453/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((79/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((791/250 : ℚ) : ℝ)))
    (hx : (((11953/20000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((34673/20000 : ℚ) : ℝ))) (hy : (((11953/20000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((34673/20000 : ℚ) : ℝ))) (hz : (((11953/20000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((34673/20000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (71877007/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell15Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell15Weight59⟩

#print axioms solution
