-- Prove2me | solution 1 for Hlawka310.movingContactCell21Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:29:44.911675+00:00
-- url     : https://prove2.me/submissions/263ee80b-cf9e-46f3-869a-a3e0455469e0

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

private def minor310Cell21Weight0Corner0 : MinorBoxPowers := ⟨⟨(5004051516348,5008400319669),(5004051516348,5008400319669)⟩,⟨(9529600682205,9530176807355),(9529600682205,9530176807355)⟩,⟨(10485469432557,10486093907520),(10485469432557,10486093907520)⟩,⟨(7588488382426,7595542378537),(7588488382426,7595542378537)⟩,⟨(46930877156010,46947840102554),(46948428298625,46965401693566)⟩⟩
private theorem minor310Cell21Weight0Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (785909049/5000000000 : ℝ)≤minorWeight p (120719/150000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (120719/150000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((785909049/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight0Corner0.range
    (RatInterval.point (120719/150000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight0Corner1 : MinorBoxPowers := ⟨⟨(5004051516348,5008400319669),(5004051516348,5008400319669)⟩,⟨(10485469432557,10486093907520),(10485469432557,10486093907520)⟩,⟨(10485469432557,10486093907520),(10485469432557,10486093907520)⟩,⟨(7863840385919,7870205787508),(7863840385919,7870205787508)⟩,⟨(49993234037989,50012042781999),(50011399277661,50030219104178)⟩⟩
private theorem minor310Cell21Weight0Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (785909049/5000000000 : ℝ)≤minorWeight p (120719/150000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (120719/150000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((785909049/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight0Corner1.range
    (RatInterval.point (120719/150000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight0Corner2 : MinorBoxPowers := ⟨⟨(6049131594674,6052948004100),(6049131594674,6052948004100)⟩,⟨(9529600682205,9530176807355),(9529600682205,9530176807355)⟩,⟨(10485469432557,10486093907520),(10485469432557,10486093907520)⟩,⟨(8144242786684,8149873688085),(8144242786684,8149873688085)⟩,⟨(50283052712949,50302038457415),(50299371589305,50318367311810)⟩⟩
private theorem minor310Cell21Weight0Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (785909049/5000000000 : ℝ)≤minorWeight p (128119/150000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (128119/150000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((785909049/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight0Corner2.range
    (RatInterval.point (128119/150000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight0Corner3 : MinorBoxPowers := ⟨⟨(6049131594674,6052948004100),(6049131594674,6052948004100)⟩,⟨(10485469432557,10486093907520),(10485469432557,10486093907520)⟩,⟨(10485469432557,10486093907520),(10485469432557,10486093907520)⟩,⟨(8439760609896,8444582344596),(8439760609896,8444582344596)⟩,⟨(53430966565968,53451899535556),(53447854797865,53468798333448)⟩⟩
private theorem minor310Cell21Weight0Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (785909049/5000000000 : ℝ)≤minorWeight p (128119/150000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (128119/150000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((785909049/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight0Corner3.range
    (RatInterval.point (128119/150000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight0 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(120719/150000:ℚ), (128119/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (785909049/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight0Corner0Sound p hp) (minor310Cell21Weight0Corner1Sound p hp) (minor310Cell21Weight0Corner2Sound p hp) (minor310Cell21Weight0Corner3Sound p hp)


private def minor310Cell21Weight1Corner0 : MinorBoxPowers := ⟨⟨(9529600682205,9530176807355),(9529600682205,9530176807355)⟩,⟨(9529600682205,9530176807355),(9529600682205,9530176807355)⟩,⟨(6049131594674,6052948004100),(6049131594674,6052948004100)⟩,⟨(9647271117008,9648437630423),(9647271117008,9648437630423)⟩,⟨(47213349965679,47230481257592),(47229102669745,47246243361457)⟩⟩
private theorem minor310Cell21Weight1Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1937363727/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (128119/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (128119/150000:ℚ))
  have h0 : (((1937363727/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (128119/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight1Corner1 : MinorBoxPowers := ⟨⟨(9529600682205,9530176807355),(9529600682205,9530176807355)⟩,⟨(10485469432557,10486093907520),(10485469432557,10486093907520)⟩,⟨(6049131594674,6052948004100),(6049131594674,6052948004100)⟩,⟨(9997327056536,9997336055150),(9997327056536,9997336055150)⟩,⟨(50283052712949,50302038457415),(50299371589305,50318367311810)⟩⟩
private theorem minor310Cell21Weight1Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1937363727/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (128119/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (128119/150000:ℚ))
  have h0 : (((1937363727/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (128119/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight1Corner2 : MinorBoxPowers := ⟨⟨(10485469432557,10486093907520),(10485469432557,10486093907520)⟩,⟨(9529600682205,9530176807355),(9529600682205,9530176807355)⟩,⟨(6049131594674,6052948004100),(6049131594674,6052948004100)⟩,⟨(9997327056536,9997336055150),(9997327056536,9997336055150)⟩,⟨(50283052712949,50302038457415),(50299371589305,50318367311810)⟩⟩
private theorem minor310Cell21Weight1Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1937363727/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (128119/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (128119/150000:ℚ))
  have h0 : (((1937363727/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (128119/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight1Corner3 : MinorBoxPowers := ⟨⟨(10485469432557,10486093907520),(10485469432557,10486093907520)⟩,⟨(10485469432557,10486093907520),(10485469432557,10486093907520)⟩,⟨(6049131594674,6052948004100),(6049131594674,6052948004100)⟩,⟨(10358851041791,10360084946630),(10358851041791,10360084946630)⟩,⟨(53430966565968,53451899535556),(53447854797865,53468798333448)⟩⟩
private theorem minor310Cell21Weight1Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1937363727/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (128119/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (128119/150000:ℚ))
  have h0 : (((1937363727/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (128119/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight1 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(120719/150000:ℚ), (128119/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1937363727/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(120719/150000:ℚ), (128119/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight1Corner0Sound p hp) (minor310Cell21Weight1Corner1Sound p hp) (minor310Cell21Weight1Corner2Sound p hp) (minor310Cell21Weight1Corner3Sound p hp)


private theorem minor310Cell21Weight2First (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(19631/150000:ℚ), (31531/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (31531/150000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (31531/150000 : ℝ)
  have h2 : (⟨(31531/150000:ℚ), (31531/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (31531/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(3823503741/2500000000000:ℚ), (17427954541/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19631/150000:ℚ) (15294014964,15418925364)) (right:=powerIntervalFromScaled (31531/150000:ℚ) (69278263884,69711818164)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(86612478013957/10000000000000:ℚ), (86847701509871/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (86612478013957,86847701509871)) (right:=powerIntervalFromScaled (197/100:ℚ) (86612478013957,86847701509871)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(86627772028921/10000000000000:ℚ), (17383482665607/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(51283641041121/5000000000000:ℚ), (51628943516853/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(17319565971/2500000000000:ℚ), (17427954541/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31531/150000:ℚ) (69278263884,69711818164)) (right:=powerIntervalFromScaled (31531/150000:ℚ) (69278263884,69711818164)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(28986025609/1000000000000:ℚ), (291953094471/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(102275328987771/10000000000000:ℚ), (6435501673601/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (102275328987771/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell21Weight2Second (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((31531/150000 : ℝ)^p+(197/100 : ℝ)^p) (31531/150000 : ℝ) := by
  let v0 : ℝ := (31531/150000 : ℝ)
  have h0 : (⟨(31531/150000:ℚ), (31531/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (31531/150000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(17319565971/2500000000000:ℚ), (17427954541/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31531/150000:ℚ) (69278263884,69711818164)) (right:=powerIntervalFromScaled (31531/150000:ℚ) (69278263884,69711818164)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(86612478013957/10000000000000:ℚ), (86847701509871/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (86612478013957,86847701509871)) (right:=powerIntervalFromScaled (197/100:ℚ) (86612478013957,86847701509871)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(86681756277841/10000000000000:ℚ), (17383482665607/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(102631199432963/10000000000000:ℚ), (51628943516853/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(28986025609/1000000000000:ℚ), (291953094471/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(25584811584623/2500000000000:ℚ), (6435501673601/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (25584811584623/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell21Weight2Data : MinorBoxPowers := ⟨⟨(69278263884,69711818164),(69278263884,69711818164)⟩,⟨(69278263884,69711818164),(69278263884,69711818164)⟩,⟨(86612478013957,86847701509871),(86612478013957,86847701509871)⟩,⟨(245814812562,248901135349),(245814812562,248901135349)⟩,⟨(381825625539417,382150835810124),(383579157211289,383906272164697)⟩⟩

private theorem minor310Cell21Weight2 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(19631/150000:ℚ), (31531/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(19631/150000:ℚ), (31531/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(6518713/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(19631/150000:ℚ), (31531/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(19631/150000:ℚ), (31531/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell21Weight2First p hp y hy)
  have boundY : minorWeight p (31531/150000 : ℝ) y (197/100 : ℝ)≤minorWeight p (31531/150000 : ℝ) (31531/150000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (31531/150000 : ℝ) y,minorWeight_swap p (31531/150000 : ℝ) (31531/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(31531/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell21Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell21Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (31531/150000:ℚ)) (RatInterval.point_contains (31531/150000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell21Weight2Data.range (RatInterval.point (31531/150000:ℚ)) (RatInterval.point (31531/150000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((6518713/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell21Weight3First (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(19631/150000 : ℝ)^p) (31531/150000 : ℝ) := by
  let v0 : ℝ := (19631/150000 : ℝ)
  have h0 : (⟨(19631/150000:ℚ), (19631/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19631/150000:ℚ)
  let v2 : ℝ := (31531/150000 : ℝ)
  have h2 : (⟨(31531/150000:ℚ), (31531/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (31531/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(86612478013957/10000000000000:ℚ), (95564670971483/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (86612478013957,86847701509871)) (right:=powerIntervalFromScaled (203/100:ℚ) (95294401043303,95564670971483)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(3823503741/2500000000000:ℚ), (3854731341/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19631/150000:ℚ) (15294014964,15418925364)) (right:=powerIntervalFromScaled (19631/150000:ℚ) (15294014964,15418925364)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(86627772028921/10000000000000:ℚ), (95580089896847/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(51283641041121/5000000000000:ℚ), (22709829359491/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(17319565971/2500000000000:ℚ), (17427954541/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31531/150000:ℚ) (69278263884,69711818164)) (right:=powerIntervalFromScaled (31531/150000:ℚ) (69278263884,69711818164)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(28986025609/1000000000000:ℚ), (291953094471/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(102275328987771/10000000000000:ℚ), (22651857308273/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (102275328987771/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell21Weight3Second (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((31531/150000 : ℝ)^p+(19631/150000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (31531/150000 : ℝ)
  have h0 : (⟨(31531/150000:ℚ), (31531/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (31531/150000:ℚ)
  let v2 : ℝ := (19631/150000 : ℝ)
  have h2 : (⟨(19631/150000:ℚ), (19631/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19631/150000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(17319565971/2500000000000:ℚ), (17427954541/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31531/150000:ℚ) (69278263884,69711818164)) (right:=powerIntervalFromScaled (31531/150000:ℚ) (69278263884,69711818164)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(3823503741/2500000000000:ℚ), (3854731341/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19631/150000:ℚ) (15294014964,15418925364)) (right:=powerIntervalFromScaled (19631/150000:ℚ) (15294014964,15418925364)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1321441857/156250000000:ℚ), (10641342941/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(25033394539/2500000000000:ℚ), (6320957707/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(86612478013957/10000000000000:ℚ), (86847701509871/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (86612478013957,86847701509871)) (right:=powerIntervalFromScaled (197/100:ℚ) (86612478013957,86847701509871)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(90596652002599/2500000000000:ℚ), (18185908696167/500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-11363063760787/312500000000:ℚ), (-90571368171771/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-90571368171771/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell21Weight3Data : MinorBoxPowers := ⟨⟨(69278263884,69711818164),(69278263884,69711818164)⟩,⟨(86612478013957,86847701509871),(86612478013957,86847701509871)⟩,⟨(15294014964,15418925364),(15294014964,15418925364)⟩,⟨(3508568027224,3520962913015),(3508568027224,3520962913015)⟩,⟨(381425123975501,381749899486214),(383175614533772,383502290993431)⟩⟩

private theorem minor310Cell21Weight3 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(19631/150000:ℚ), (31531/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(19631/150000:ℚ), (31531/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(19631/150000 : ℝ)^p) : minorWeight p x y z≤(23077681/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(19631/150000:ℚ), (31531/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(19631/150000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell21Weight3First p hp y hy)
  have boundY : minorWeight p (31531/150000 : ℝ) y (19631/150000 : ℝ)≤minorWeight p (31531/150000 : ℝ) (197/100 : ℝ) (19631/150000 : ℝ) := by
    rw [minorWeight_swap p (31531/150000 : ℝ) y,minorWeight_swap p (31531/150000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(31531/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell21Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell21Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (31531/150000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (19631/150000:ℚ))
  have exactUpper : ((minor310Cell21Weight3Data.range (RatInterval.point (31531/150000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (19631/150000:ℚ))).hi:ℝ)≤
      (((23077681/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell21Weight4Corner0 : MinorBoxPowers := ⟨⟨(14177701839719,14183920826316),(14177701839719,14183920826316)⟩,⟨(14177701839719,14183920826316),(14177701839719,14183920826316)⟩,⟨(19092314265591,19107831892759),(19092314265591,19107831892759)⟩,⟨(12964389819098,12975765858798),(12964389819098,12975765858798)⟩,⟨(138054787669767,138139520953203),(138191949148430,138276798712317)⟩⟩
private theorem minor310Cell21Weight4Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (425652697/5000000000 : ℝ)≤minorWeight p (167381/150000 : ℝ) (167381/150000 : ℝ) (183781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167381/150000:ℚ))
    (RatInterval.point_contains (167381/150000:ℚ)) (RatInterval.point_contains (183781/150000:ℚ))
  have h0 : (((425652697/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight4Corner0.range
    (RatInterval.point (167381/150000:ℚ)) (RatInterval.point (167381/150000:ℚ))
    (RatInterval.point (183781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight4Corner1 : MinorBoxPowers := ⟨⟨(14177701839719,14183920826316),(14177701839719,14183920826316)⟩,⟨(19092314265591,19107831892759),(19092314265591,19107831892759)⟩,⟨(19092314265591,19107831892759),(19092314265591,19107831892759)⟩,⟨(14481578822134,14499706433679),(14481578822134,14499706433679)⟩,⟨(163010430065937,163116815391259),(163206006959991,163312565695463)⟩⟩
private theorem minor310Cell21Weight4Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (425652697/5000000000 : ℝ)≤minorWeight p (167381/150000 : ℝ) (183781/150000 : ℝ) (183781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167381/150000:ℚ))
    (RatInterval.point_contains (183781/150000:ℚ)) (RatInterval.point_contains (183781/150000:ℚ))
  have h0 : (((425652697/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight4Corner1.range
    (RatInterval.point (167381/150000:ℚ)) (RatInterval.point (183781/150000:ℚ))
    (RatInterval.point (183781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight4Corner2 : MinorBoxPowers := ⟨⟨(19092314265591,19107831892759),(19092314265591,19107831892759)⟩,⟨(14177701839719,14183920826316),(14177701839719,14183920826316)⟩,⟨(19092314265591,19107831892759),(19092314265591,19107831892759)⟩,⟨(14481578822134,14499706433679),(14481578822134,14499706433679)⟩,⟨(163010430065937,163116815391259),(163206006959991,163312565695463)⟩⟩
private theorem minor310Cell21Weight4Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (425652697/5000000000 : ℝ)≤minorWeight p (183781/150000 : ℝ) (167381/150000 : ℝ) (183781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (183781/150000:ℚ))
    (RatInterval.point_contains (167381/150000:ℚ)) (RatInterval.point_contains (183781/150000:ℚ))
  have h0 : (((425652697/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight4Corner2.range
    (RatInterval.point (183781/150000:ℚ)) (RatInterval.point (167381/150000:ℚ))
    (RatInterval.point (183781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight4Corner3 : MinorBoxPowers := ⟨⟨(19092314265591,19107831892759),(19092314265591,19107831892759)⟩,⟨(19092314265591,19107831892759),(19092314265591,19107831892759)⟩,⟨(19092314265591,19107831892759),(19092314265591,19107831892759)⟩,⟨(16176320529390,16202626415328),(16176320529390,16202626415328)⟩,⟨(189627214960335,189757679347619),(189887127891088,190017831934610)⟩⟩
private theorem minor310Cell21Weight4Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (425652697/5000000000 : ℝ)≤minorWeight p (183781/150000 : ℝ) (183781/150000 : ℝ) (183781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (183781/150000:ℚ))
    (RatInterval.point_contains (183781/150000:ℚ)) (RatInterval.point_contains (183781/150000:ℚ))
  have h0 : (((425652697/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight4Corner3.range
    (RatInterval.point (183781/150000:ℚ)) (RatInterval.point (183781/150000:ℚ))
    (RatInterval.point (183781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight4 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167381/150000:ℚ), (183781/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167381/150000:ℚ), (183781/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167381/150000:ℚ), (183781/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (425652697/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167381/150000:ℚ), (183781/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight4Corner0Sound p hp) (minor310Cell21Weight4Corner1Sound p hp) (minor310Cell21Weight4Corner2Sound p hp) (minor310Cell21Weight4Corner3Sound p hp)


private def minor310Cell21Weight5Corner0 : MinorBoxPowers := ⟨⟨(4681102159417,4685562498431),(4681102159417,4685562498431)⟩,⟨(9074616674485,9075722364372),(9074616674485,9075722364372)⟩,⟨(10986863362257,10988162473145),(10986863362257,10988162473145)⟩,⟨(7268434729589,7276246842105),(7268434729589,7276246842105)⟩,⟨(46059649311905,46076095547743),(46081197252149,46097656221525)⟩⟩
private theorem minor310Cell21Weight5Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1493539761/10000000000 : ℝ)≤minorWeight p (118219/150000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (118219/150000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1493539761/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight5Corner0.range
    (RatInterval.point (118219/150000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight5Corner1 : MinorBoxPowers := ⟨⟨(4681102159417,4685562498431),(4681102159417,4685562498431)⟩,⟨(10986863362257,10988162473145),(10986863362257,10988162473145)⟩,⟨(10986863362257,10988162473145),(10986863362257,10988162473145)⟩,⟨(7805607287983,7812121056508),(7805607287983,7812121056508)⟩,⟨(52218959186868,52239137157639),(52242274827906,52262467261166)⟩⟩
private theorem minor310Cell21Weight5Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1493539761/10000000000 : ℝ)≤minorWeight p (118219/150000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (118219/150000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1493539761/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight5Corner1.range
    (RatInterval.point (118219/150000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight5Corner2 : MinorBoxPowers := ⟨⟨(6433529910617,6437091226983),(6433529910617,6437091226983)⟩,⟨(9074616674485,9075722364372),(9074616674485,9075722364372)⟩,⟨(10986863362257,10988162473145),(10986863362257,10988162473145)⟩,⟨(8182838008369,8188365247680),(8182838008369,8188365247680)⟩,⟨(51692183838093,51712035705748),(51711809556145,51731673550769)⟩⟩
private theorem minor310Cell21Weight5Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1493539761/10000000000 : ℝ)≤minorWeight p (130619/150000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (130619/150000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1493539761/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight5Corner2.range
    (RatInterval.point (130619/150000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight5Corner3 : MinorBoxPowers := ⟨⟨(6433529910617,6437091226983),(6433529910617,6437091226983)⟩,⟨(10986863362257,10988162473145),(10986863362257,10988162473145)⟩,⟨(10986863362257,10988162473145),(10986863362257,10988162473145)⟩,⟨(8787589401401,8791414304367),(8787589401401,8791414304367)⟩,⟨(58136635082446,58160559045247),(58157889073233,58181826753137)⟩⟩
private theorem minor310Cell21Weight5Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1493539761/10000000000 : ℝ)≤minorWeight p (130619/150000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (130619/150000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1493539761/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight5Corner3.range
    (RatInterval.point (130619/150000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight5 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(118219/150000:ℚ), (130619/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1493539761/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight5Corner0Sound p hp) (minor310Cell21Weight5Corner1Sound p hp) (minor310Cell21Weight5Corner2Sound p hp) (minor310Cell21Weight5Corner3Sound p hp)


private def minor310Cell21Weight6Corner0 : MinorBoxPowers := ⟨⟨(9074616674485,9075722364372),(9074616674485,9075722364372)⟩,⟨(9074616674485,9075722364372),(9074616674485,9075722364372)⟩,⟨(6433529910617,6437091226983),(6433529910617,6437091226983)⟩,⟨(9301856612713,9304123506340),(9301856612713,9304123506340)⟩,⟨(45559177667672,45575328820431),(45577216079526,45593377845660)⟩⟩
private theorem minor310Cell21Weight6Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1843364397/10000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (130619/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (130619/150000:ℚ))
  have h0 : (((1843364397/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (130619/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight6Corner1 : MinorBoxPowers := ⟨⟨(9074616674485,9075722364372),(9074616674485,9075722364372)⟩,⟨(10986863362257,10988162473145),(10986863362257,10988162473145)⟩,⟨(6433529910617,6437091226983),(6433529910617,6437091226983)⟩,⟨(9989308904762,9989344882534),(9989308904762,9989344882534)⟩,⟨(51692183838093,51712035705748),(51711809556145,51731673550769)⟩⟩
private theorem minor310Cell21Weight6Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1843364397/10000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (130619/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (130619/150000:ℚ))
  have h0 : (((1843364397/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (130619/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight6Corner2 : MinorBoxPowers := ⟨⟨(10986863362257,10988162473145),(10986863362257,10988162473145)⟩,⟨(9074616674485,9075722364372),(9074616674485,9075722364372)⟩,⟨(6433529910617,6437091226983),(6433529910617,6437091226983)⟩,⟨(9989308904762,9989344882534),(9989308904762,9989344882534)⟩,⟨(51692183838093,51712035705748),(51711809556145,51731673550769)⟩⟩
private theorem minor310Cell21Weight6Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1843364397/10000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (130619/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (130619/150000:ℚ))
  have h0 : (((1843364397/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (130619/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight6Corner3 : MinorBoxPowers := ⟨⟨(10986863362257,10988162473145),(10986863362257,10988162473145)⟩,⟨(10986863362257,10988162473145),(10986863362257,10988162473145)⟩,⟨(6433529910617,6437091226983),(6433529910617,6437091226983)⟩,⟨(10725030801041,10727567253446),(10725030801041,10727567253446)⟩,⟨(58136635082446,58160559045247),(58157889073233,58181826753137)⟩⟩
private theorem minor310Cell21Weight6Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1843364397/10000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (130619/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (130619/150000:ℚ))
  have h0 : (((1843364397/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (130619/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight6 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(118219/150000:ℚ), (130619/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1843364397/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(118219/150000:ℚ), (130619/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight6Corner0Sound p hp) (minor310Cell21Weight6Corner1Sound p hp) (minor310Cell21Weight6Corner2Sound p hp) (minor310Cell21Weight6Corner3Sound p hp)


private theorem minor310Cell21Weight7First (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(14881/150000:ℚ), (36281/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (36281/150000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (36281/150000 : ℝ)
  have h2 : (⟨(36281/150000:ℚ), (36281/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36281/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1264742899/2000000000000:ℚ), (108979336517/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14881/150000:ℚ) (6323714495,6382430448)) (right:=powerIntervalFromScaled (36281/150000:ℚ) (108362374123,108979336517)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(82482289640031/10000000000000:ℚ), (82701219761903/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (82482289640031,82701219761903)) (right:=powerIntervalFromScaled (97/50:ℚ) (82482289640031,82701219761903)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(41244306677263/5000000000000:ℚ), (4140509954921/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(48833259105879/5000000000000:ℚ), (98378516528923/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(108362374123/10000000000000:ℚ), (108979336517/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36281/150000:ℚ) (108362374123,108979336517)) (right:=powerIntervalFromScaled (36281/150000:ℚ) (108362374123,108979336517)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(45338817333/1000000000000:ℚ), (228202730667/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(12151264093803/1250000000000:ℚ), (97925128355593/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (12151264093803/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell21Weight7Second (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((36281/150000 : ℝ)^p+(97/50 : ℝ)^p) (36281/150000 : ℝ) := by
  let v0 : ℝ := (36281/150000 : ℝ)
  have h0 : (⟨(36281/150000:ℚ), (36281/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36281/150000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(108362374123/10000000000000:ℚ), (108979336517/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36281/150000:ℚ) (108362374123,108979336517)) (right:=powerIntervalFromScaled (36281/150000:ℚ) (108362374123,108979336517)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(82482289640031/10000000000000:ℚ), (82701219761903/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (82482289640031,82701219761903)) (right:=powerIntervalFromScaled (97/50:ℚ) (82482289640031,82701219761903)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(41295326007077/5000000000000:ℚ), (4140509954921/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(48893665992379/5000000000000:ℚ), (98378516528923/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(45338817333/1000000000000:ℚ), (228202730667/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(3041591453857/312500000000:ℚ), (97925128355593/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (3041591453857/312500000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell21Weight7Data : MinorBoxPowers := ⟨⟨(108362374123,108979336517),(108362374123,108979336517)⟩,⟨(108362374123,108979336517),(108362374123,108979336517)⟩,⟨(82482289640031,82701219761903),(82482289640031,82701219761903)⟩,⟨(343087633062,347005501180),(343087633062,347005501180)⟩,⟨(352241899754528,352535267487009),(353824323424811,354119380103544)⟩⟩

private theorem minor310Cell21Weight7 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(14881/150000:ℚ), (36281/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(14881/150000:ℚ), (36281/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(9851341/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(14881/150000:ℚ), (36281/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(14881/150000:ℚ), (36281/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell21Weight7First p hp y hy)
  have boundY : minorWeight p (36281/150000 : ℝ) y (97/50 : ℝ)≤minorWeight p (36281/150000 : ℝ) (36281/150000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (36281/150000 : ℝ) y,minorWeight_swap p (36281/150000 : ℝ) (36281/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(36281/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell21Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell21Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (36281/150000:ℚ)) (RatInterval.point_contains (36281/150000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell21Weight7Data.range (RatInterval.point (36281/150000:ℚ)) (RatInterval.point (36281/150000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((9851341/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell21Weight8First (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(14881/150000 : ℝ)^p) (36281/150000 : ℝ) := by
  let v0 : ℝ := (14881/150000 : ℝ)
  have h0 : (⟨(14881/150000:ℚ), (14881/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14881/150000:ℚ)
  let v2 : ℝ := (36281/150000 : ℝ)
  have h2 : (⟨(36281/150000:ℚ), (36281/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36281/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(82482289640031/10000000000000:ℚ), (50070128142483/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (82482289640031,82701219761903)) (right:=powerIntervalFromScaled (103/50:ℚ) (99851186461908,100140256284966)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1264742899/2000000000000:ℚ), (398901903/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14881/150000:ℚ) (6323714495,6382430448)) (right:=powerIntervalFromScaled (14881/150000:ℚ) (6323714495,6382430448)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(41244306677263/5000000000000:ℚ), (50073319357707/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(48833259105879/5000000000000:ℚ), (14871775849239/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(108362374123/10000000000000:ℚ), (108979336517/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36281/150000:ℚ) (108362374123,108979336517)) (right:=powerIntervalFromScaled (36281/150000:ℚ) (108362374123,108979336517)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(45338817333/1000000000000:ℚ), (228202730667/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(12151264093803/1250000000000:ℚ), (59260409310291/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (12151264093803/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell21Weight8Second (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((36281/150000 : ℝ)^p+(14881/150000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (36281/150000 : ℝ)
  have h0 : (⟨(36281/150000:ℚ), (36281/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36281/150000:ℚ)
  let v2 : ℝ := (14881/150000 : ℝ)
  have h2 : (⟨(14881/150000:ℚ), (14881/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14881/150000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(108362374123/10000000000000:ℚ), (108979336517/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36281/150000:ℚ) (108362374123,108979336517)) (right:=powerIntervalFromScaled (36281/150000:ℚ) (108362374123,108979336517)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(1264742899/2000000000000:ℚ), (398901903/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14881/150000:ℚ) (6323714495,6382430448)) (right:=powerIntervalFromScaled (14881/150000:ℚ) (6323714495,6382430448)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(57343044309/5000000000000:ℚ), (23072353393/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(135788328923/10000000000000:ℚ), (27409955831/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(82482289640031/10000000000000:ℚ), (82701219761903/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (82482289640031,82701219761903)) (right:=powerIntervalFromScaled (97/50:ℚ) (82482289640031,82701219761903)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(345105899853889/10000000000000:ℚ), (6927054167257/200000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-346216920033927/10000000000000:ℚ), (-172484425037367/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-172484425037367/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell21Weight8Data : MinorBoxPowers := ⟨⟨(108362374123,108979336517),(108362374123,108979336517)⟩,⟨(82482289640031,82701219761903),(82482289640031,82701219761903)⟩,⟨(6323714495,6382430448),(6323714495,6382430448)⟩,⟨(4070155362283,4082492806422),(4070155362283,4082492806422)⟩,⟨(351509478343485,351802064913478),(353086551628326,353380820664844)⟩⟩

private theorem minor310Cell21Weight8 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(14881/150000:ℚ), (36281/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(14881/150000:ℚ), (36281/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(14881/150000 : ℝ)^p) : minorWeight p x y z≤(29035439/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(14881/150000:ℚ), (36281/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(14881/150000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell21Weight8First p hp y hy)
  have boundY : minorWeight p (36281/150000 : ℝ) y (14881/150000 : ℝ)≤minorWeight p (36281/150000 : ℝ) (97/50 : ℝ) (14881/150000 : ℝ) := by
    rw [minorWeight_swap p (36281/150000 : ℝ) y,minorWeight_swap p (36281/150000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(36281/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell21Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell21Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (36281/150000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (14881/150000:ℚ))
  have exactUpper : ((minor310Cell21Weight8Data.range (RatInterval.point (36281/150000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (14881/150000:ℚ))).hi:ℝ)≤
      (((29035439/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell21Weight9Corner0 : MinorBoxPowers := ⟨⟨(12374632751914,12377945485505),(12374632751914,12377945485505)⟩,⟨(12374632751914,12377945485505),(12374632751914,12377945485505)⟩,⟨(21505485723429,21526183169611),(21505485723429,21526183169611)⟩,⟨(11717042524637,11723316752994),(11717042524637,11723316752994)⟩,⟨(132253389216552,132333233885406),(132385125341323,132465080368221)⟩⟩
private theorem minor310Cell21Weight9Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (152153509/2000000000 : ℝ)≤minorWeight p (160381/150000 : ℝ) (160381/150000 : ℝ) (190781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (160381/150000:ℚ))
    (RatInterval.point_contains (160381/150000:ℚ)) (RatInterval.point_contains (190781/150000:ℚ))
  have h0 : (((152153509/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight9Corner0.range
    (RatInterval.point (160381/150000:ℚ)) (RatInterval.point (160381/150000:ℚ))
    (RatInterval.point (190781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight9Corner1 : MinorBoxPowers := ⟨⟨(12374632751914,12377945485505),(12374632751914,12377945485505)⟩,⟨(21505485723429,21526183169611),(21505485723429,21526183169611)⟩,⟨(21505485723429,21526183169611),(21505485723429,21526183169611)⟩,⟨(14390322780256,14408028454756),(14390322780256,14408028454756)⟩,⟨(179190454230046,179311365394820),(179434380870422,179555513720173)⟩⟩
private theorem minor310Cell21Weight9Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (152153509/2000000000 : ℝ)≤minorWeight p (160381/150000 : ℝ) (190781/150000 : ℝ) (190781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (160381/150000:ℚ))
    (RatInterval.point_contains (190781/150000:ℚ)) (RatInterval.point_contains (190781/150000:ℚ))
  have h0 : (((152153509/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight9Corner1.range
    (RatInterval.point (160381/150000:ℚ)) (RatInterval.point (190781/150000:ℚ))
    (RatInterval.point (190781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight9Corner2 : MinorBoxPowers := ⟨⟨(21505485723429,21526183169611),(21505485723429,21526183169611)⟩,⟨(12374632751914,12377945485505),(12374632751914,12377945485505)⟩,⟨(21505485723429,21526183169611),(21505485723429,21526183169611)⟩,⟨(14390322780256,14408028454756),(14390322780256,14408028454756)⟩,⟨(179190454230046,179311365394820),(179434380870422,179555513720173)⟩⟩
private theorem minor310Cell21Weight9Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (152153509/2000000000 : ℝ)≤minorWeight p (190781/150000 : ℝ) (160381/150000 : ℝ) (190781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (190781/150000:ℚ))
    (RatInterval.point_contains (160381/150000:ℚ)) (RatInterval.point_contains (190781/150000:ℚ))
  have h0 : (((152153509/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight9Corner2.range
    (RatInterval.point (190781/150000:ℚ)) (RatInterval.point (160381/150000:ℚ))
    (RatInterval.point (190781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight9Corner3 : MinorBoxPowers := ⟨⟨(21505485723429,21526183169611),(21505485723429,21526183169611)⟩,⟨(21505485723429,21526183169611),(21505485723429,21526183169611)⟩,⟨(21505485723429,21526183169611),(21505485723429,21526183169611)⟩,⟨(17673520368687,17707555662525),(17673520368687,17707555662525)⟩,⟨(231764822678333,231935156029535),(232141004483852,232311702370255)⟩⟩
private theorem minor310Cell21Weight9Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (152153509/2000000000 : ℝ)≤minorWeight p (190781/150000 : ℝ) (190781/150000 : ℝ) (190781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (190781/150000:ℚ))
    (RatInterval.point_contains (190781/150000:ℚ)) (RatInterval.point_contains (190781/150000:ℚ))
  have h0 : (((152153509/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight9Corner3.range
    (RatInterval.point (190781/150000:ℚ)) (RatInterval.point (190781/150000:ℚ))
    (RatInterval.point (190781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight9 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(160381/150000:ℚ), (190781/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(160381/150000:ℚ), (190781/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(160381/150000:ℚ), (190781/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (152153509/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(160381/150000:ℚ), (190781/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight9Corner0Sound p hp) (minor310Cell21Weight9Corner1Sound p hp) (minor310Cell21Weight9Corner2Sound p hp) (minor310Cell21Weight9Corner3Sound p hp)


private def minor310Cell21Weight10Corner0 : MinorBoxPowers := ⟨⟨(4372755154680,4377295913749),(4372755154680,4377295913749)⟩,⟨(8634769495661,8636359957304),(8634769495661,8636359957304)⟩,⟨(11504460804045,11506486544508),(11504460804045,11506486544508)⟩,⟨(6956204483946,6964710562742),(6956204483946,6964710562742)⟩,⟨(45338248767407,45354270066528),(45363687979465,45379724217988)⟩⟩
private theorem minor310Cell21Weight10Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1415498697/10000000000 : ℝ)≤minorWeight p (38573/50000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (38573/50000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1415498697/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight10Corner0.range
    (RatInterval.point (38573/50000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight10Corner1 : MinorBoxPowers := ⟨⟨(4372755154680,4377295913749),(4372755154680,4377295913749)⟩,⟨(11504460804045,11506486544508),(11504460804045,11506486544508)⟩,⟨(11504460804045,11506486544508),(11504460804045,11506486544508)⟩,⟨(7741738320884,7748413137342),(7741738320884,7748413137342)⟩,⟨(54642033130409,54663726935961),(54670943882731,54692655928347)⟩⟩
private theorem minor310Cell21Weight10Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1415498697/10000000000 : ℝ)≤minorWeight p (38573/50000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (38573/50000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1415498697/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight10Corner1.range
    (RatInterval.point (38573/50000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight10Corner2 : MinorBoxPowers := ⟨⟨(6834367598602,6837632248681),(6834367598602,6837632248681)⟩,⟨(8634769495661,8636359957304),(8634769495661,8636359957304)⟩,⟨(11504460804045,11506486544508),(11504460804045,11506486544508)⟩,⟨(8215703641834,8221142126031),(8215703641834,8221142126031)⟩,⟨(53276125443433,53296961596092),(53299040103739,53319890577533)⟩⟩
private theorem minor310Cell21Weight10Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1415498697/10000000000 : ℝ)≤minorWeight p (44373/50000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (44373/50000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1415498697/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight10Corner2.range
    (RatInterval.point (44373/50000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight10Corner3 : MinorBoxPowers := ⟨⟨(6834367598602,6837632248681),(6834367598602,6837632248681)⟩,⟨(11504460804045,11506486544508),(11504460804045,11506486544508)⟩,⟨(11504460804045,11506486544508),(11504460804045,11506486544508)⟩,⟨(9143467226100,9146224395033),(9143467226100,9146224395033)⟩,⟨(63176870490685,63204096838852),(63202984217428,63230227927080)⟩⟩
private theorem minor310Cell21Weight10Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1415498697/10000000000 : ℝ)≤minorWeight p (44373/50000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (44373/50000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1415498697/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight10Corner3.range
    (RatInterval.point (44373/50000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight10 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(38573/50000:ℚ), (44373/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1415498697/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight10Corner0Sound p hp) (minor310Cell21Weight10Corner1Sound p hp) (minor310Cell21Weight10Corner2Sound p hp) (minor310Cell21Weight10Corner3Sound p hp)


private def minor310Cell21Weight11Corner0 : MinorBoxPowers := ⟨⟨(8634769495661,8636359957304),(8634769495661,8636359957304)⟩,⟨(8634769495661,8636359957304),(8634769495661,8636359957304)⟩,⟨(6834367598602,6837632248681),(6834367598602,6837632248681)⟩,⟨(8963714404122,8967016810029),(8963714404122,8967016810029)⟩,⟨(44072992136595,44088274653577),(44092863420639,44108157475413)⟩⟩
private theorem minor310Cell21Weight11Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (877632369/5000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (44373/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (44373/50000:ℚ))
  have h0 : (((877632369/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (44373/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight11Corner1 : MinorBoxPowers := ⟨⟨(8634769495661,8636359957304),(8634769495661,8636359957304)⟩,⟨(11504460804045,11506486544508),(11504460804045,11506486544508)⟩,⟨(6834367598602,6837632248681),(6834367598602,6837632248681)⟩,⟨(9975947581761,9976028469193),(9975947581761,9976028469193)⟩,⟨(53276125443433,53296961596092),(53299040103739,53319890577533)⟩⟩
private theorem minor310Cell21Weight11Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (877632369/5000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (44373/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (44373/50000:ℚ))
  have h0 : (((877632369/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (44373/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight11Corner2 : MinorBoxPowers := ⟨⟨(11504460804045,11506486544508),(11504460804045,11506486544508)⟩,⟨(8634769495661,8636359957304),(8634769495661,8636359957304)⟩,⟨(6834367598602,6837632248681),(6834367598602,6837632248681)⟩,⟨(9975947581761,9976028469193),(9975947581761,9976028469193)⟩,⟨(53276125443433,53296961596092),(53299040103739,53319890577533)⟩⟩
private theorem minor310Cell21Weight11Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (877632369/5000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (44373/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (44373/50000:ℚ))
  have h0 : (((877632369/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (44373/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight11Corner3 : MinorBoxPowers := ⟨⟨(11504460804045,11506486544508),(11504460804045,11506486544508)⟩,⟨(11504460804045,11506486544508),(11504460804045,11506486544508)⟩,⟨(6834367598602,6837632248681),(6834367598602,6837632248681)⟩,⟨(11098578950673,11102487837888),(11098578950673,11102487837888)⟩,⟨(63176870490685,63204096838852),(63202984217428,63230227927080)⟩⟩
private theorem minor310Cell21Weight11Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (877632369/5000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (44373/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (44373/50000:ℚ))
  have h0 : (((877632369/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (44373/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight11 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(38573/50000:ℚ), (44373/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (877632369/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(38573/50000:ℚ), (44373/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight11Corner0Sound p hp) (minor310Cell21Weight11Corner1Sound p hp) (minor310Cell21Weight11Corner2Sound p hp) (minor310Cell21Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell21Weight12First (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(3377/50000:ℚ), (13677/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (13677/50000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (13677/50000 : ℝ)
  have h2 : (⟨(13677/50000:ℚ), (13677/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13677/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(464066967/2500000000000:ℚ), (40310146031/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3377/50000:ℚ) (1856267868,1876386949)) (right:=powerIntervalFromScaled (13677/50000:ℚ) (160406678526,161240584124)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(39244630610911/5000000000000:ℚ), (78692687004829/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (78489261221822,78692687004829)) (right:=powerIntervalFromScaled (191/100:ℚ) (78489261221822,78692687004829)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(7849111748969/1000000000000:ℚ), (78853927588953/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(5808342694237/625000000000:ℚ), (93678465975677/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(80203339263/5000000000000:ℚ), (40310146031/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13677/50000:ℚ) (160406678526,161240584124)) (right:=powerIntervalFromScaled (13677/50000:ℚ) (160406678526,161240584124)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(83892692869/1250000000000:ℚ), (84409445789/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(2306455188537/250000000000:ℚ), (3720292977309/400000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (2306455188537/250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell21Weight12Second (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((13677/50000 : ℝ)^p+(191/100 : ℝ)^p) (13677/50000 : ℝ) := by
  let v0 : ℝ := (13677/50000 : ℝ)
  have h0 : (⟨(13677/50000:ℚ), (13677/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13677/50000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(80203339263/5000000000000:ℚ), (40310146031/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13677/50000:ℚ) (160406678526,161240584124)) (right:=powerIntervalFromScaled (13677/50000:ℚ) (160406678526,161240584124)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(39244630610911/5000000000000:ℚ), (78692687004829/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (78489261221822,78692687004829)) (right:=powerIntervalFromScaled (191/100:ℚ) (78489261221822,78692687004829)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(19662416975087/2500000000000:ℚ), (78853927588953/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(23280301698503/2500000000000:ℚ), (93678465975677/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(83892692869/1250000000000:ℚ), (84409445789/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(924459312277/100000000000:ℚ), (3720292977309/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (924459312277/100000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell21Weight12Data : MinorBoxPowers := ⟨⟨(160406678526,161240584124),(160406678526,161240584124)⟩,⟨(160406678526,161240584124),(160406678526,161240584124)⟩,⟨(78489261221822,78692687004829),(78489261221822,78692687004829)⟩,⟨(459580424537,464371283406),(459580424537,464371283406)⟩,⟨(324768377009477,325032693707463),(326194545643182,326460357398487)⟩⟩

private theorem minor310Cell21Weight12 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(3377/50000:ℚ), (13677/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(3377/50000:ℚ), (13677/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(7149269/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(3377/50000:ℚ), (13677/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(3377/50000:ℚ), (13677/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell21Weight12First p hp y hy)
  have boundY : minorWeight p (13677/50000 : ℝ) y (191/100 : ℝ)≤minorWeight p (13677/50000 : ℝ) (13677/50000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (13677/50000 : ℝ) y,minorWeight_swap p (13677/50000 : ℝ) (13677/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(13677/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell21Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell21Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (13677/50000:ℚ)) (RatInterval.point_contains (13677/50000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell21Weight12Data.range (RatInterval.point (13677/50000:ℚ)) (RatInterval.point (13677/50000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((7149269/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell21Weight13First (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(3377/50000 : ℝ)^p) (13677/50000 : ℝ) := by
  let v0 : ℝ := (3377/50000 : ℝ)
  have h0 : (⟨(3377/50000:ℚ), (3377/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3377/50000:ℚ)
  let v2 : ℝ := (13677/50000 : ℝ)
  have h2 : (⟨(13677/50000:ℚ), (13677/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13677/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(39244630610911/5000000000000:ℚ), (5243199280693/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (78489261221822,78692687004829)) (right:=powerIntervalFromScaled (209/100:ℚ) (104555233191905,104863985613860)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(464066967/2500000000000:ℚ), (1876386949/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3377/50000:ℚ) (1856267868,1876386949)) (right:=powerIntervalFromScaled (3377/50000:ℚ) (1856267868,1876386949)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(7849111748969/1000000000000:ℚ), (104865862000809/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(5808342694237/625000000000:ℚ), (62290322028481/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(80203339263/5000000000000:ℚ), (40310146031/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13677/50000:ℚ) (160406678526,161240584124)) (right:=powerIntervalFromScaled (13677/50000:ℚ) (160406678526,161240584124)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(83892692869/1250000000000:ℚ), (84409445789/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(2306455188537/250000000000:ℚ), (12390950251401/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (2306455188537/250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell21Weight13Second (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((13677/50000 : ℝ)^p+(3377/50000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (13677/50000 : ℝ)
  have h0 : (⟨(13677/50000:ℚ), (13677/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13677/50000:ℚ)
  let v2 : ℝ := (3377/50000 : ℝ)
  have h2 : (⟨(3377/50000:ℚ), (3377/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3377/50000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(80203339263/5000000000000:ℚ), (40310146031/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13677/50000:ℚ) (160406678526,161240584124)) (right:=powerIntervalFromScaled (13677/50000:ℚ) (160406678526,161240584124)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(464066967/2500000000000:ℚ), (1876386949/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3377/50000:ℚ) (1856267868,1876386949)) (right:=powerIntervalFromScaled (3377/50000:ℚ) (1856267868,1876386949)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(81131473197/5000000000000:ℚ), (163116971073/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(19211932853/1000000000000:ℚ), (38756592327/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(39244630610911/5000000000000:ℚ), (78692687004829/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (78489261221822,78692687004829)) (right:=powerIntervalFromScaled (191/100:ℚ) (78489261221822,78692687004829)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(328399068952103/10000000000000:ℚ), (10298905411757/312500000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-164686426923847/5000000000000:ℚ), (-82051321497617/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-82051321497617/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell21Weight13Data : MinorBoxPowers := ⟨⟨(160406678526,161240584124),(160406678526,161240584124)⟩,⟨(78489261221822,78692687004829),(78489261221822,78692687004829)⟩,⟨(1856267868,1876386949),(1856267868,1876386949)⟩,⟨(4624325557434,4636349688718),(4624325557434,4636349688718)⟩,⟨(323667600899430,323930764651846),(325086147330232,325350797021249)⟩⟩

private theorem minor310Cell21Weight13 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(3377/50000:ℚ), (13677/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(3377/50000:ℚ), (13677/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(3377/50000 : ℝ)^p) : minorWeight p x y z≤(143244171/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(3377/50000:ℚ), (13677/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(3377/50000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell21Weight13First p hp y hy)
  have boundY : minorWeight p (13677/50000 : ℝ) y (3377/50000 : ℝ)≤minorWeight p (13677/50000 : ℝ) (191/100 : ℝ) (3377/50000 : ℝ) := by
    rw [minorWeight_swap p (13677/50000 : ℝ) y,minorWeight_swap p (13677/50000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(13677/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell21Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell21Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (13677/50000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (3377/50000:ℚ))
  have exactUpper : ((minor310Cell21Weight13Data.range (RatInterval.point (13677/50000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (3377/50000:ℚ))).hi:ℝ)≤
      (((143244171/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell21Weight14Corner0 : MinorBoxPowers := ⟨⟨(10735495491077,10736452698848),(10735495491077,10736452698848)⟩,⟨(10735495491077,10736452698848),(10735495491077,10736452698848)⟩,⟨(24119988529780,24146682415592),(24119988529780,24146682415592)⟩,⟨(10541998844633,10543878838542),(10541998844633,10543878838542)⟩,⟨(129069465308700,129146652148709),(129206039788905,129283340262567)⟩⟩
private theorem minor310Cell21Weight14Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (136523821/2000000000 : ℝ)≤minorWeight p (51127/50000 : ℝ) (51127/50000 : ℝ) (65927/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (51127/50000:ℚ))
    (RatInterval.point_contains (51127/50000:ℚ)) (RatInterval.point_contains (65927/50000:ℚ))
  have h0 : (((136523821/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight14Corner0.range
    (RatInterval.point (51127/50000:ℚ)) (RatInterval.point (51127/50000:ℚ))
    (RatInterval.point (65927/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight14Corner1 : MinorBoxPowers := ⟨⟨(10735495491077,10736452698848),(10735495491077,10736452698848)⟩,⟨(24119988529780,24146682415592),(24119988529780,24146682415592)⟩,⟨(24119988529780,24146682415592),(24119988529780,24146682415592)⟩,⟨(14244655824596,14261692059388),(14244655824596,14261692059388)⟩,⟨(199203888609046,199343237409829),(199513461182264,199653099003604)⟩⟩
private theorem minor310Cell21Weight14Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (136523821/2000000000 : ℝ)≤minorWeight p (51127/50000 : ℝ) (65927/50000 : ℝ) (65927/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (51127/50000:ℚ))
    (RatInterval.point_contains (65927/50000:ℚ)) (RatInterval.point_contains (65927/50000:ℚ))
  have h0 : (((136523821/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight14Corner1.range
    (RatInterval.point (51127/50000:ℚ)) (RatInterval.point (65927/50000:ℚ))
    (RatInterval.point (65927/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight14Corner2 : MinorBoxPowers := ⟨⟨(24119988529780,24146682415592),(24119988529780,24146682415592)⟩,⟨(10735495491077,10736452698848),(10735495491077,10736452698848)⟩,⟨(24119988529780,24146682415592),(24119988529780,24146682415592)⟩,⟨(14244655824596,14261692059388),(14244655824596,14261692059388)⟩,⟨(199203888609046,199343237409829),(199513461182264,199653099003604)⟩⟩
private theorem minor310Cell21Weight14Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (136523821/2000000000 : ℝ)≤minorWeight p (65927/50000 : ℝ) (51127/50000 : ℝ) (65927/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (65927/50000:ℚ))
    (RatInterval.point_contains (51127/50000:ℚ)) (RatInterval.point_contains (65927/50000:ℚ))
  have h0 : (((136523821/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight14Corner2.range
    (RatInterval.point (65927/50000:ℚ)) (RatInterval.point (51127/50000:ℚ))
    (RatInterval.point (65927/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight14Corner3 : MinorBoxPowers := ⟨⟨(24119988529780,24146682415592),(24119988529780,24146682415592)⟩,⟨(24119988529780,24146682415592),(24119988529780,24146682415592)⟩,⟨(24119988529780,24146682415592),(24119988529780,24146682415592)⟩,⟨(19247793758248,19290420869911),(19247793758248,19290420869911)⟩,⟨(281224888770065,281444296776028),(281749808256317,281969748701510)⟩⟩
private theorem minor310Cell21Weight14Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (136523821/2000000000 : ℝ)≤minorWeight p (65927/50000 : ℝ) (65927/50000 : ℝ) (65927/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (65927/50000:ℚ))
    (RatInterval.point_contains (65927/50000:ℚ)) (RatInterval.point_contains (65927/50000:ℚ))
  have h0 : (((136523821/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight14Corner3.range
    (RatInterval.point (65927/50000:ℚ)) (RatInterval.point (65927/50000:ℚ))
    (RatInterval.point (65927/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight14 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(51127/50000:ℚ), (65927/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(51127/50000:ℚ), (65927/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(51127/50000:ℚ), (65927/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (136523821/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(51127/50000:ℚ), (65927/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight14Corner0Sound p hp) (minor310Cell21Weight14Corner1Sound p hp) (minor310Cell21Weight14Corner2Sound p hp) (minor310Cell21Weight14Corner3Sound p hp)


private def minor310Cell21Weight15Corner0 : MinorBoxPowers := ⟨⟨(4078644387845,4083236445945),(4078644387845,4083236445945)⟩,⟨(8209781473038,8211813658688),(8209781473038,8211813658688)⟩,⟨(12038541521567,12041347739268),(12038541521567,12041347739268)⟩,⟨(6651745433859,6660882866419),(6651745433859,6660882866419)⟩,⟨(44762791297488,44778475549641),(44792050286358,44807751634017)⟩⟩
private theorem minor310Cell21Weight15Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (267653321/2000000000 : ℝ)≤minorWeight p (113219/150000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (113219/150000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((267653321/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight15Corner0.range
    (RatInterval.point (113219/150000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight15Corner1 : MinorBoxPowers := ⟨⟨(4078644387845,4083236445945),(4078644387845,4083236445945)⟩,⟨(12038541521567,12041347739268),(12038541521567,12041347739268)⟩,⟨(12038541521567,12041347739268),(12038541521567,12041347739268)⟩,⟨(7672256221248,7679104229038),(7672256221248,7679104229038)⟩,⟨(57271415416154,57294782525598),(57306414449020,57329804024736)⟩⟩
private theorem minor310Cell21Weight15Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (267653321/2000000000 : ℝ)≤minorWeight p (113219/150000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (113219/150000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((267653321/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight15Corner1.range
    (RatInterval.point (113219/150000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight15Corner2 : MinorBoxPowers := ⟨⟨(7252019119992,7254943311886),(7252019119992,7254943311886)⟩,⟨(8209781473038,8211813658688),(8209781473038,8211813658688)⟩,⟨(12038541521567,12041347739268),(12038541521567,12041347739268)⟩,⟨(8242828673308,8248193572523),(8242828673308,8248193572523)⟩,⟨(55041862710873,55063809089227),(55068059222073,55090022172559)⟩⟩
private theorem minor310Cell21Weight15Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (267653321/2000000000 : ℝ)≤minorWeight p (135619/150000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (135619/150000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((267653321/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight15Corner2.range
    (RatInterval.point (135619/150000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight15Corner3 : MinorBoxPowers := ⟨⟨(7252019119992,7254943311886),(7252019119992,7254943311886)⟩,⟨(12038541521567,12041347739268),(12038541521567,12041347739268)⟩,⟨(12038541521567,12041347739268),(12038541521567,12041347739268)⟩,⟨(9507443451993,9509060497672),(9507443451993,9509060497672)⟩,⟨(68569873949381,68600737897453),(68601376937806,68632262434121)⟩⟩
private theorem minor310Cell21Weight15Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (267653321/2000000000 : ℝ)≤minorWeight p (135619/150000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (135619/150000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((267653321/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight15Corner3.range
    (RatInterval.point (135619/150000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight15 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(113219/150000:ℚ), (135619/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (267653321/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight15Corner0Sound p hp) (minor310Cell21Weight15Corner1Sound p hp) (minor310Cell21Weight15Corner2Sound p hp) (minor310Cell21Weight15Corner3Sound p hp)


private def minor310Cell21Weight16Corner0 : MinorBoxPowers := ⟨⟨(8209781473038,8211813658688),(8209781473038,8211813658688)⟩,⟨(8209781473038,8211813658688),(8209781473038,8211813658688)⟩,⟨(7252019119992,7254943311886),(7252019119992,7254943311886)⟩,⟨(8632802000154,8637076322843),(8632802000154,8637076322843)⟩,⟨(42748499387065,42763017640320),(42769779057843,42784309514897)⟩⟩
private theorem minor310Cell21Weight16Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1672614947/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (135619/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (135619/150000:ℚ))
  have h0 : (((1672614947/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (135619/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight16Corner1 : MinorBoxPowers := ⟨⟨(8209781473038,8211813658688),(8209781473038,8211813658688)⟩,⟨(12038541521567,12041347739268),(12038541521567,12041347739268)⟩,⟨(7252019119992,7254943311886),(7252019119992,7254943311886)⟩,⟨(9957246486815,9957390130916),(9957246486815,9957390130916)⟩,⟨(55041862710873,55063809089227),(55068059222073,55090022172559)⟩⟩
private theorem minor310Cell21Weight16Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1672614947/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (135619/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (135619/150000:ℚ))
  have h0 : (((1672614947/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (135619/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight16Corner2 : MinorBoxPowers := ⟨⟨(12038541521567,12041347739268),(12038541521567,12041347739268)⟩,⟨(8209781473038,8211813658688),(8209781473038,8211813658688)⟩,⟨(7252019119992,7254943311886),(7252019119992,7254943311886)⟩,⟨(9957246486815,9957390130916),(9957246486815,9957390130916)⟩,⟨(55041862710873,55063809089227),(55068059222073,55090022172559)⟩⟩
private theorem minor310Cell21Weight16Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1672614947/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (135619/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (135619/150000:ℚ))
  have h0 : (((1672614947/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (135619/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight16Corner3 : MinorBoxPowers := ⟨⟨(12038541521567,12041347739268),(12038541521567,12041347739268)⟩,⟨(12038541521567,12041347739268),(12038541521567,12041347739268)⟩,⟨(7252019119992,7254943311886),(7252019119992,7254943311886)⟩,⟨(11479534800106,11484887247205),(11479534800106,11484887247205)⟩,⟨(68569873949381,68600737897453),(68601376937806,68632262434121)⟩⟩
private theorem minor310Cell21Weight16Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1672614947/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (135619/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (135619/150000:ℚ))
  have h0 : (((1672614947/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (135619/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight16 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(113219/150000:ℚ), (135619/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1672614947/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(113219/150000:ℚ), (135619/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight16Corner0Sound p hp) (minor310Cell21Weight16Corner1Sound p hp) (minor310Cell21Weight16Corner2Sound p hp) (minor310Cell21Weight16Corner3Sound p hp)


private theorem minor310Cell21Weight17First (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(5381/150000:ℚ), (45781/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (45781/150000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (45781/150000 : ℝ)
  have h2 : (⟨(45781/150000:ℚ), (45781/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (45781/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(246951849/10000000000000:ℚ), (114266085699/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5381/150000:ℚ) (246951849,250261014)) (right:=powerIntervalFromScaled (45781/150000:ℚ) (227449885300,228532171398)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(37315442532971/5000000000000:ℚ), (74819572677707/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (74630885065942,74819572677707)) (right:=powerIntervalFromScaled (47/25:ℚ) (74630885065942,74819572677707)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(74631132017791/10000000000000:ℚ), (15009620969821/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(11045407538633/1250000000000:ℚ), (89157148560737/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(2274498853/100000000000:ℚ), (114266085699/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45781/150000:ℚ) (227449885300,228532171398)) (right:=powerIntervalFromScaled (45781/150000:ℚ) (227449885300,228532171398)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(190330064019/2000000000000:ℚ), (191418546763/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(87406167575249/10000000000000:ℚ), (44102749120321/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (87406167575249/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell21Weight17Second (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((45781/150000 : ℝ)^p+(47/25 : ℝ)^p) (45781/150000 : ℝ) := by
  let v0 : ℝ := (45781/150000 : ℝ)
  have h0 : (⟨(45781/150000:ℚ), (45781/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (45781/150000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(2274498853/100000000000:ℚ), (114266085699/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45781/150000:ℚ) (227449885300,228532171398)) (right:=powerIntervalFromScaled (45781/150000:ℚ) (227449885300,228532171398)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(37315442532971/5000000000000:ℚ), (74819572677707/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (74630885065942,74819572677707)) (right:=powerIntervalFromScaled (47/25:ℚ) (74630885065942,74819572677707)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(37429167475621/5000000000000:ℚ), (15009620969821/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8863226858227/1000000000000:ℚ), (89157148560737/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(190330064019/2000000000000:ℚ), (191418546763/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(17535035169691/2000000000000:ℚ), (44102749120321/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (17535035169691/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell21Weight17Data : MinorBoxPowers := ⟨⟨(227449885300,228532171398),(227449885300,228532171398)⟩,⟨(227449885300,228532171398),(227449885300,228532171398)⟩,⟨(74630885065942,74819572677707),(74630885065942,74819572677707)⟩,⟨(596204680840,601892080781),(596204680840,601892080781)⟩,⟨(299315168748945,299553055548707),(300598934875816,300838142921277)⟩⟩

private theorem minor310Cell21Weight17 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(5381/150000:ℚ), (45781/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(5381/150000:ℚ), (45781/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(10054487/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(5381/150000:ℚ), (45781/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(5381/150000:ℚ), (45781/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell21Weight17First p hp y hy)
  have boundY : minorWeight p (45781/150000 : ℝ) y (47/25 : ℝ)≤minorWeight p (45781/150000 : ℝ) (45781/150000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (45781/150000 : ℝ) y,minorWeight_swap p (45781/150000 : ℝ) (45781/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(45781/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell21Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell21Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (45781/150000:ℚ)) (RatInterval.point_contains (45781/150000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell21Weight17Data.range (RatInterval.point (45781/150000:ℚ)) (RatInterval.point (45781/150000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((10054487/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell21Weight18First (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(5381/150000 : ℝ)^p) (45781/150000 : ℝ) := by
  let v0 : ℝ := (5381/150000 : ℝ)
  have h0 : (⟨(5381/150000:ℚ), (5381/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5381/150000:ℚ)
  let v2 : ℝ := (45781/150000 : ℝ)
  have h2 : (⟨(45781/150000:ℚ), (45781/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (45781/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(37315442532971/5000000000000:ℚ), (54869212735693/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (74630885065942,74819572677707)) (right:=powerIntervalFromScaled (53/25:ℚ) (109409083790813,109738425471386)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(246951849/10000000000000:ℚ), (125130507/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5381/150000:ℚ) (246951849,250261014)) (right:=powerIntervalFromScaled (5381/150000:ℚ) (246951849,250261014)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(74631132017791/10000000000000:ℚ), (274346689331/25000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(11045407538633/1250000000000:ℚ), (32592386692523/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(2274498853/100000000000:ℚ), (114266085699/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45781/150000:ℚ) (227449885300,228532171398)) (right:=powerIntervalFromScaled (45781/150000:ℚ) (227449885300,228532171398)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(190330064019/2000000000000:ℚ), (191418546763/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(87406167575249/10000000000000:ℚ), (129417896449997/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (87406167575249/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell21Weight18Second (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((45781/150000 : ℝ)^p+(5381/150000 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (45781/150000 : ℝ)
  have h0 : (⟨(45781/150000:ℚ), (45781/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (45781/150000:ℚ)
  let v2 : ℝ := (5381/150000 : ℝ)
  have h2 : (⟨(5381/150000:ℚ), (5381/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5381/150000:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(2274498853/100000000000:ℚ), (114266085699/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45781/150000:ℚ) (227449885300,228532171398)) (right:=powerIntervalFromScaled (45781/150000:ℚ) (227449885300,228532171398)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(246951849/10000000000000:ℚ), (125130507/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5381/150000:ℚ) (246951849,250261014)) (right:=powerIntervalFromScaled (5381/150000:ℚ) (246951849,250261014)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(227696837149/10000000000000:ℚ), (57195608103/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(16849565949/625000000000:ℚ), (135896764853/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(37315442532971/5000000000000:ℚ), (74819572677707/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (74630885065942,74819572677707)) (right:=powerIntervalFromScaled (47/25:ℚ) (74630885065942,74819572677707)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(312255623115901/10000000000000:ℚ), (313344370374237/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-313074777319053/10000000000000:ℚ), (-62396765917239/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-62396765917239/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell21Weight18Data : MinorBoxPowers := ⟨⟨(227449885300,228532171398),(227449885300,228532171398)⟩,⟨(74630885065942,74819572677707),(74630885065942,74819572677707)⟩,⟨(246951849,250261014),(246951849,250261014)⟩,⟨(5168889115025,5180387039352),(5168889115025,5180387039352)⟩,⟨(297789805408169,298026123986836),(299063660146854,299301288245966)⟩⟩

private theorem minor310Cell21Weight18 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(5381/150000:ℚ), (45781/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(5381/150000:ℚ), (45781/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(5381/150000 : ℝ)^p) : minorWeight p x y z≤(34792239/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(5381/150000:ℚ), (45781/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(5381/150000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell21Weight18First p hp y hy)
  have boundY : minorWeight p (45781/150000 : ℝ) y (5381/150000 : ℝ)≤minorWeight p (45781/150000 : ℝ) (47/25 : ℝ) (5381/150000 : ℝ) := by
    rw [minorWeight_swap p (45781/150000 : ℝ) y,minorWeight_swap p (45781/150000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(45781/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell21Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell21Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (45781/150000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (5381/150000:ℚ))
  have exactUpper : ((minor310Cell21Weight18Data.range (RatInterval.point (45781/150000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (5381/150000:ℚ))).hi:ℝ)≤
      (((34792239/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell21Weight19Corner0 : MinorBoxPowers := ⟨⟨(9250949723494,9251853492268),(9250949723494,9251853492268)⟩,⟨(9250949723494,9251853492268),(9250949723494,9251853492268)⟩,⟨(26944597895126,26978170834406),(26944597895126,26978170834406)⟩,⟨(9436236971482,9438080802254),(9436236971482,9438080802254)⟩,⟨(128380613428762,128457227641429),(128549159289594,128625913530989)⟩⟩
private theorem minor310Cell21Weight19Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (122962397/2000000000 : ℝ)≤minorWeight p (146381/150000 : ℝ) (146381/150000 : ℝ) (204781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (146381/150000:ℚ))
    (RatInterval.point_contains (146381/150000:ℚ)) (RatInterval.point_contains (204781/150000:ℚ))
  have h0 : (((122962397/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight19Corner0.range
    (RatInterval.point (146381/150000:ℚ)) (RatInterval.point (146381/150000:ℚ))
    (RatInterval.point (204781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight19Corner1 : MinorBoxPowers := ⟨⟨(9250949723494,9251853492268),(9250949723494,9251853492268)⟩,⟨(26944597895126,26978170834406),(26944597895126,26978170834406)⟩,⟨(26944597895126,26978170834406),(26944597895126,26978170834406)⟩,⟨(14044838563680,14060964735300),(14044838563680,14060964735300)⟩,⟨(223490415199163,223652766865592),(223896651877364,224059393757294)⟩⟩
private theorem minor310Cell21Weight19Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (122962397/2000000000 : ℝ)≤minorWeight p (146381/150000 : ℝ) (204781/150000 : ℝ) (204781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (146381/150000:ℚ))
    (RatInterval.point_contains (204781/150000:ℚ)) (RatInterval.point_contains (204781/150000:ℚ))
  have h0 : (((122962397/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight19Corner1.range
    (RatInterval.point (146381/150000:ℚ)) (RatInterval.point (204781/150000:ℚ))
    (RatInterval.point (204781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight19Corner2 : MinorBoxPowers := ⟨⟨(26944597895126,26978170834406),(26944597895126,26978170834406)⟩,⟨(9250949723494,9251853492268),(9250949723494,9251853492268)⟩,⟨(26944597895126,26978170834406),(26944597895126,26978170834406)⟩,⟨(14044838563680,14060964735300),(14044838563680,14060964735300)⟩,⟨(223490415199163,223652766865592),(223896651877364,224059393757294)⟩⟩
private theorem minor310Cell21Weight19Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (122962397/2000000000 : ℝ)≤minorWeight p (204781/150000 : ℝ) (146381/150000 : ℝ) (204781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (204781/150000:ℚ))
    (RatInterval.point_contains (146381/150000:ℚ)) (RatInterval.point_contains (204781/150000:ℚ))
  have h0 : (((122962397/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight19Corner2.range
    (RatInterval.point (204781/150000:ℚ)) (RatInterval.point (146381/150000:ℚ))
    (RatInterval.point (204781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight19Corner3 : MinorBoxPowers := ⟨⟨(26944597895126,26978170834406),(26944597895126,26978170834406)⟩,⟨(26944597895126,26978170834406),(26944597895126,26978170834406)⟩,⟨(26944597895126,26978170834406),(26944597895126,26978170834406)⟩,⟨(20900169686276,20952285310852),(20900169686276,20952285310852)⟩,⟨(338951751492280,339231000827425),(339664080308669,339944083314620)⟩⟩
private theorem minor310Cell21Weight19Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (122962397/2000000000 : ℝ)≤minorWeight p (204781/150000 : ℝ) (204781/150000 : ℝ) (204781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (204781/150000:ℚ))
    (RatInterval.point_contains (204781/150000:ℚ)) (RatInterval.point_contains (204781/150000:ℚ))
  have h0 : (((122962397/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight19Corner3.range
    (RatInterval.point (204781/150000:ℚ)) (RatInterval.point (204781/150000:ℚ))
    (RatInterval.point (204781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight19 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(146381/150000:ℚ), (204781/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(146381/150000:ℚ), (204781/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(146381/150000:ℚ), (204781/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (122962397/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(146381/150000:ℚ), (204781/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight19Corner0Sound p hp) (minor310Cell21Weight19Corner1Sound p hp) (minor310Cell21Weight19Corner2Sound p hp) (minor310Cell21Weight19Corner3Sound p hp)


private def minor310Cell21Weight20Corner0 : MinorBoxPowers := ⟨⟨(3798405228799,3803021420087),(3798405228799,3803021420087)⟩,⟨(7799375752705,7801808337410),(7799375752705,7801808337410)⟩,⟨(12589386018388,12593028436113),(12589386018388,12593028436113)⟩,⟨(6355004793093,6364712514453),(6355004793093,6364712514453)⟩,⟨(44329958987791,44345390867820),(44362999274168,44378450384319)⟩⟩
private theorem minor310Cell21Weight20Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1262338759/10000000000 : ℝ)≤minorWeight p (110719/150000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (110719/150000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1262338759/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight20Corner0.range
    (RatInterval.point (110719/150000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight20Corner1 : MinorBoxPowers := ⟨⟨(3798405228799,3803021420087),(3798405228799,3803021420087)⟩,⟨(12589386018388,12593028436113),(12589386018388,12593028436113)⟩,⟨(12589386018388,12593028436113),(12589386018388,12593028436113)⟩,⟨(7597186003932,7604218756173),(7597186003932,7604218756173)⟩,⟨(60116548780814,60141758271930),(60158180371804,60183417059195)⟩⟩
private theorem minor310Cell21Weight20Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1262338759/10000000000 : ℝ)≤minorWeight p (110719/150000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (110719/150000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1262338759/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight20Corner1.range
    (RatInterval.point (110719/150000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight20Corner2 : MinorBoxPowers := ⟨⟨(7686860260722,7689397947953),(7686860260722,7689397947953)⟩,⟨(7799375752705,7801808337410),(7799375752705,7801808337410)⟩,⟨(12589386018388,12593028436113),(12589386018388,12593028436113)⟩,⟨(8264204055824,8269510756536),(8264204055824,8269510756536)⟩,⟨(56996974854741,57020165971355),(57026456135995,57049666143530)⟩⟩
private theorem minor310Cell21Weight20Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1262338759/10000000000 : ℝ)≤minorWeight p (138119/150000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (138119/150000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1262338759/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight20Corner2.range
    (RatInterval.point (138119/150000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight20Corner3 : MinorBoxPowers := ⟨⟨(7686860260722,7689397947953),(7686860260722,7689397947953)⟩,⟨(12589386018388,12593028436113),(12589386018388,12593028436113)⟩,⟨(12589386018388,12593028436113),(12589386018388,12593028436113)⟩,⟨(9879566960325,9879970015367),(9879566960325,9879970015367)⟩,⟨(74334537706668,74369399564487),(74371996661307,74406884848744)⟩⟩
private theorem minor310Cell21Weight20Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1262338759/10000000000 : ℝ)≤minorWeight p (138119/150000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (138119/150000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1262338759/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight20Corner3.range
    (RatInterval.point (138119/150000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight20 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(110719/150000:ℚ), (138119/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1262338759/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight20Corner0Sound p hp) (minor310Cell21Weight20Corner1Sound p hp) (minor310Cell21Weight20Corner2Sound p hp) (minor310Cell21Weight20Corner3Sound p hp)


private def minor310Cell21Weight21Corner0 : MinorBoxPowers := ⟨⟨(7799375752705,7801808337410),(7799375752705,7801808337410)⟩,⟨(7799375752705,7801808337410),(7799375752705,7801808337410)⟩,⟨(7686860260722,7689397947953),(7686860260722,7689397947953)⟩,⟨(8309076491170,8314260414883),(8309076491170,8314260414883)⟩,⟨(41579949406677,41593801339339),(41602237988709,41616102559402)⟩⟩
private theorem minor310Cell21Weight21Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (99687829/625000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (138119/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (138119/150000:ℚ))
  have h0 : (((99687829/625000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (138119/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight21Corner1 : MinorBoxPowers := ⟨⟨(7799375752705,7801808337410),(7799375752705,7801808337410)⟩,⟨(12589386018388,12593028436113),(12589386018388,12593028436113)⟩,⟨(7686860260722,7689397947953),(7686860260722,7689397947953)⟩,⟨(9933210387650,9933434518369),(9933210387650,9933434518369)⟩,⟨(56996974854741,57020165971355),(57026456135995,57049666143530)⟩⟩
private theorem minor310Cell21Weight21Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (99687829/625000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (138119/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (138119/150000:ℚ))
  have h0 : (((99687829/625000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (138119/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight21Corner2 : MinorBoxPowers := ⟨⟨(12589386018388,12593028436113),(12589386018388,12593028436113)⟩,⟨(7799375752705,7801808337410),(7799375752705,7801808337410)⟩,⟨(7686860260722,7689397947953),(7686860260722,7689397947953)⟩,⟨(9933210387650,9933434518369),(9933210387650,9933434518369)⟩,⟨(56996974854741,57020165971355),(57026456135995,57049666143530)⟩⟩
private theorem minor310Cell21Weight21Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (99687829/625000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (138119/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (138119/150000:ℚ))
  have h0 : (((99687829/625000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (138119/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight21Corner3 : MinorBoxPowers := ⟨⟨(12589386018388,12593028436113),(12589386018388,12593028436113)⟩,⟨(12589386018388,12593028436113),(12589386018388,12593028436113)⟩,⟨(7686860260722,7689397947953),(7686860260722,7689397947953)⟩,⟨(11867937303728,11874805667057),(11867937303728,11874805667057)⟩,⟨(74334537706668,74369399564487),(74371996661307,74406884848744)⟩⟩
private theorem minor310Cell21Weight21Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (99687829/625000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (138119/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (138119/150000:ℚ))
  have h0 : (((99687829/625000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (138119/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight21 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(110719/150000:ℚ), (138119/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (99687829/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(110719/150000:ℚ), (138119/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight21Corner0Sound p hp) (minor310Cell21Weight21Corner1Sound p hp) (minor310Cell21Weight21Corner2Sound p hp) (minor310Cell21Weight21Corner3Sound p hp)


private theorem minor310Cell21Weight22First (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(631/150000:ℚ), (50531/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (50531/150000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (50531/150000 : ℝ)
  have h2 : (⟨(50531/150000:ℚ), (50531/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (50531/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(266141/10000000000000:ℚ), (312934728387/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (631/150000:ℚ) (266141,272033)) (right:=powerIntervalFromScaled (50531/150000:ℚ) (311575735452,312934728387)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(70904660716417/10000000000000:ℚ), (35539676840773/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (70904660716417,71079353681546)) (right:=powerIntervalFromScaled (37/20:ℚ) (70904660716417,71079353681546)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(35452330491279/5000000000000:ℚ), (71392288409933/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(20987779650837/2500000000000:ℚ), (84814038631001/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(77893933863/2500000000000:ℚ), (312934728387/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (50531/150000:ℚ) (311575735452,312934728387)) (right:=powerIntervalFromScaled (50531/150000:ℚ) (311575735452,312934728387)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1303632877131/10000000000000:ℚ), (262114128497/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(82640547960863/10000000000000:ℚ), (8351040575387/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (82640547960863/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell21Weight22Second (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((50531/150000 : ℝ)^p+(37/20 : ℝ)^p) (50531/150000 : ℝ) := by
  let v0 : ℝ := (50531/150000 : ℝ)
  have h0 : (⟨(50531/150000:ℚ), (50531/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (50531/150000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(77893933863/2500000000000:ℚ), (312934728387/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (50531/150000:ℚ) (311575735452,312934728387)) (right:=powerIntervalFromScaled (50531/150000:ℚ) (311575735452,312934728387)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(70904660716417/10000000000000:ℚ), (35539676840773/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (70904660716417,71079353681546)) (right:=powerIntervalFromScaled (37/20:ℚ) (70904660716417,71079353681546)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(71216236451869/10000000000000:ℚ), (71392288409933/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(21080005989753/2500000000000:ℚ), (84814038631001/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1303632877131/10000000000000:ℚ), (262114128497/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(83009453316527/10000000000000:ℚ), (8351040575387/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (83009453316527/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell21Weight22Data : MinorBoxPowers := ⟨⟨(311575735452,312934728387),(311575735452,312934728387)⟩,⟨(311575735452,312934728387),(311575735452,312934728387)⟩,⟨(70904660716417,71079353681546),(70904660716417,71079353681546)⟩,⟨(753807965100,760398040483),(753807965100,760398040483)⟩,⟨(275793888172789,276007800911213),(276948135164680,277163213731253)⟩⟩

private theorem minor310Cell21Weight22 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(631/150000:ℚ), (50531/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(631/150000:ℚ), (50531/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(6892811/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(631/150000:ℚ), (50531/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(631/150000:ℚ), (50531/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell21Weight22First p hp y hy)
  have boundY : minorWeight p (50531/150000 : ℝ) y (37/20 : ℝ)≤minorWeight p (50531/150000 : ℝ) (50531/150000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (50531/150000 : ℝ) y,minorWeight_swap p (50531/150000 : ℝ) (50531/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(50531/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell21Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell21Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (50531/150000:ℚ)) (RatInterval.point_contains (50531/150000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell21Weight22Data.range (RatInterval.point (50531/150000:ℚ)) (RatInterval.point (50531/150000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((6892811/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell21Weight23First (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(631/150000 : ℝ)^p) (50531/150000 : ℝ) := by
  let v0 : ℝ := (631/150000 : ℝ)
  have h0 : (⟨(631/150000:ℚ), (631/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (631/150000:ℚ)
  let v2 : ℝ := (50531/150000 : ℝ)
  have h2 : (⟨(50531/150000:ℚ), (50531/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (50531/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(70904660716417/10000000000000:ℚ), (11476614930643/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (70904660716417,71079353681546)) (right:=powerIntervalFromScaled (43/20:ℚ) (114415287540696,114766149306430)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(266141/10000000000000:ℚ), (272033/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (631/150000:ℚ) (266141,272033)) (right:=powerIntervalFromScaled (631/150000:ℚ) (266141,272033)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(35452330491279/5000000000000:ℚ), (114766149578463/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(20987779650837/2500000000000:ℚ), (27268437139843/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(77893933863/2500000000000:ℚ), (312934728387/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (50531/150000:ℚ) (311575735452,312934728387)) (right:=powerIntervalFromScaled (50531/150000:ℚ) (311575735452,312934728387)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1303632877131/10000000000000:ℚ), (262114128497/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(82640547960863/10000000000000:ℚ), (33759638205521/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (82640547960863/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell21Weight23Second (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((50531/150000 : ℝ)^p+(631/150000 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (50531/150000 : ℝ)
  have h0 : (⟨(50531/150000:ℚ), (50531/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (50531/150000:ℚ)
  let v2 : ℝ := (631/150000 : ℝ)
  have h2 : (⟨(631/150000:ℚ), (631/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (631/150000:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(77893933863/2500000000000:ℚ), (312934728387/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (50531/150000:ℚ) (311575735452,312934728387)) (right:=powerIntervalFromScaled (50531/150000:ℚ) (311575735452,312934728387)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(266141/10000000000000:ℚ), (272033/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (631/150000:ℚ) (266141,272033)) (right:=powerIntervalFromScaled (631/150000:ℚ) (266141,272033)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(311576001593/10000000000000:ℚ), (15646750021/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(184452992943/5000000000000:ℚ), (371766780499/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(70904660716417/10000000000000:ℚ), (35539676840773/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (70904660716417,71079353681546)) (right:=powerIntervalFromScaled (37/20:ℚ) (70904660716417,71079353681546)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(18541568777343/625000000000:ℚ), (59536066643663/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-297311427232429/10000000000000:ℚ), (-296293333656989/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-296293333656989/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell21Weight23Data : MinorBoxPowers := ⟨⟨(311575735452,312934728387),(311575735452,312934728387)⟩,⟨(70904660716417,71079353681546),(70904660716417,71079353681546)⟩,⟨(266141,272033),(266141,272033)⟩,⟨(5702041507530,5712836843469),(5702041507530,5712836843469)⟩,⟨(273771507979900,273983380774516),(274913485379247,275126509640933)⟩⟩

private theorem minor310Cell21Weight23 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(631/150000:ℚ), (50531/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(631/150000:ℚ), (50531/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(631/150000 : ℝ)^p) : minorWeight p x y z≤(208671709/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(631/150000:ℚ), (50531/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(631/150000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell21Weight23First p hp y hy)
  have boundY : minorWeight p (50531/150000 : ℝ) y (631/150000 : ℝ)≤minorWeight p (50531/150000 : ℝ) (37/20 : ℝ) (631/150000 : ℝ) := by
    rw [minorWeight_swap p (50531/150000 : ℝ) y,minorWeight_swap p (50531/150000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(50531/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell21Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell21Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (50531/150000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (631/150000:ℚ))
  have exactUpper : ((minor310Cell21Weight23Data.range (RatInterval.point (50531/150000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (631/150000:ℚ))).hi:ℝ)≤
      (((208671709/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell21Weight24Corner0 : MinorBoxPowers := ⟨⟨(7913016415290,7915340781150),(7913016415290,7915340781150)⟩,⟨(7913016415290,7915340781150),(7913016415290,7915340781150)⟩,⟨(29988146383549,30029548674986),(29988146383549,30029548674986)⟩,⟨(8399140869035,8404075913408),(8399140869035,8404075913408)⟩,⟨(130136567141946,130214642736548),(130357178487780,130435438078325)⟩⟩
private theorem minor310Cell21Weight24Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (136125339/2500000000 : ℝ)≤minorWeight p (139381/150000 : ℝ) (139381/150000 : ℝ) (211781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (139381/150000:ℚ))
    (RatInterval.point_contains (139381/150000:ℚ)) (RatInterval.point_contains (211781/150000:ℚ))
  have h0 : (((136125339/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight24Corner0.range
    (RatInterval.point (139381/150000:ℚ)) (RatInterval.point (139381/150000:ℚ))
    (RatInterval.point (211781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight24Corner1 : MinorBoxPowers := ⟨⟨(7913016415290,7915340781150),(7913016415290,7915340781150)⟩,⟨(29988146383549,30029548674986),(29988146383549,30029548674986)⟩,⟨(29988146383549,30029548674986),(29988146383549,30029548674986)⟩,⟨(13791234220982,13806219268292),(13791234220982,13806219268292)⟩,⟨(252556542804420,252747232171023),(253090689639367,253281907382939)⟩⟩
private theorem minor310Cell21Weight24Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (136125339/2500000000 : ℝ)≤minorWeight p (139381/150000 : ℝ) (211781/150000 : ℝ) (211781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (139381/150000:ℚ))
    (RatInterval.point_contains (211781/150000:ℚ)) (RatInterval.point_contains (211781/150000:ℚ))
  have h0 : (((136125339/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight24Corner1.range
    (RatInterval.point (139381/150000:ℚ)) (RatInterval.point (211781/150000:ℚ))
    (RatInterval.point (211781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight24Corner2 : MinorBoxPowers := ⟨⟨(29988146383549,30029548674986),(29988146383549,30029548674986)⟩,⟨(7913016415290,7915340781150),(7913016415290,7915340781150)⟩,⟨(29988146383549,30029548674986),(29988146383549,30029548674986)⟩,⟨(13791234220982,13806219268292),(13791234220982,13806219268292)⟩,⟨(252556542804420,252747232171023),(253090689639367,253281907382939)⟩⟩
private theorem minor310Cell21Weight24Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (136125339/2500000000 : ℝ)≤minorWeight p (211781/150000 : ℝ) (139381/150000 : ℝ) (211781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (211781/150000:ℚ))
    (RatInterval.point_contains (139381/150000:ℚ)) (RatInterval.point_contains (211781/150000:ℚ))
  have h0 : (((136125339/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight24Corner2.range
    (RatInterval.point (211781/150000:ℚ)) (RatInterval.point (139381/150000:ℚ))
    (RatInterval.point (211781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight24Corner3 : MinorBoxPowers := ⟨⟨(29988146383549,30029548674986),(29988146383549,30029548674986)⟩,⟨(29988146383549,30029548674986),(29988146383549,30029548674986)⟩,⟨(29988146383549,30029548674986),(29988146383549,30029548674986)⟩,⟨(22631654366023,22694189019597),(22631654366023,22694189019597)⟩,⟨(405972277269833,406323877638735),(406917678458484,407270319035764)⟩⟩
private theorem minor310Cell21Weight24Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (136125339/2500000000 : ℝ)≤minorWeight p (211781/150000 : ℝ) (211781/150000 : ℝ) (211781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (211781/150000:ℚ))
    (RatInterval.point_contains (211781/150000:ℚ)) (RatInterval.point_contains (211781/150000:ℚ))
  have h0 : (((136125339/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight24Corner3.range
    (RatInterval.point (211781/150000:ℚ)) (RatInterval.point (211781/150000:ℚ))
    (RatInterval.point (211781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight24 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(139381/150000:ℚ), (211781/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(139381/150000:ℚ), (211781/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(139381/150000:ℚ), (211781/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (136125339/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(139381/150000:ℚ), (211781/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight24Corner0Sound p hp) (minor310Cell21Weight24Corner1Sound p hp) (minor310Cell21Weight24Corner2Sound p hp) (minor310Cell21Weight24Corner3Sound p hp)


private def minor310Cell21Weight25Corner0 : MinorBoxPowers := ⟨⟨(3531674558171,3536289631984),(3531674558171,3536289631984)⟩,⟨(7403276310128,7406069669061),(7403276310128,7406069669061)⟩,⟨(13157275529434,13161811766013),(13157275529434,13161811766013)⟩,⟨(6065929184663,6076147687554),(6065929184663,6076147687554)⟩,⟨(44036992149004,44052253768782),(44073807430720,44089090421042)⟩⟩
private theorem minor310Cell21Weight25Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (237626989/2000000000 : ℝ)≤minorWeight p (36073/50000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (36073/50000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((237626989/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight25Corner0.range
    (RatInterval.point (36073/50000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight25Corner1 : MinorBoxPowers := ⟨⟨(3531674558171,3536289631984),(3531674558171,3536289631984)⟩,⟨(13157275529434,13161811766013),(13157275529434,13161811766013)⟩,⟨(13157275529434,13161811766013),(13157275529434,13161811766013)⟩,⟨(7516555030890,7523783436439),(7516555030890,7523783436439)⟩,⟨(63187350997155,63214584312893),(63236213319108,63263479124490)⟩⟩
private theorem minor310Cell21Weight25Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (237626989/2000000000 : ℝ)≤minorWeight p (36073/50000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (36073/50000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((237626989/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight25Corner1.range
    (RatInterval.point (36073/50000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight25Corner2 : MinorBoxPowers := ⟨⟨(8139268111436,8141370957476),(8139268111436,8141370957476)⟩,⟨(7403276310128,7406069669061),(7403276310128,7406069669061)⟩,⟨(13157275529434,13161811766013),(13157275529434,13161811766013)⟩,⟨(8279822687289,8285086745927),(8279822687289,8285086745927)⟩,⟨(59149635363396,59174215114977),(59182413587403,59207014626864)⟩⟩
private theorem minor310Cell21Weight25Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (237626989/2000000000 : ℝ)≤minorWeight p (46873/50000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (46873/50000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((237626989/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight25Corner2.range
    (RatInterval.point (46873/50000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight25Corner3 : MinorBoxPowers := ⟨⟨(8139268111436,8141370957476),(8139268111436,8141370957476)⟩,⟨(13157275529434,13161811766013),(13157275529434,13161811766013)⟩,⟨(13157275529434,13161811766013),(13157275529434,13161811766013)⟩,⟨(10258999885097,10259886157653),(10258999885097,10259886157653)⟩,⟨(80490460159895,80529706647076),(80534480635738,80573758884028)⟩⟩
private theorem minor310Cell21Weight25Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (237626989/2000000000 : ℝ)≤minorWeight p (46873/50000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (46873/50000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((237626989/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight25Corner3.range
    (RatInterval.point (46873/50000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight25 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(36073/50000:ℚ), (46873/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (237626989/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight25Corner0Sound p hp) (minor310Cell21Weight25Corner1Sound p hp) (minor310Cell21Weight25Corner2Sound p hp) (minor310Cell21Weight25Corner3Sound p hp)


private def minor310Cell21Weight26Corner0 : MinorBoxPowers := ⟨⟨(7403276310128,7406069669061),(7403276310128,7406069669061)⟩,⟨(7403276310128,7406069669061),(7403276310128,7406069669061)⟩,⟨(8139268111436,8141370957476),(8139268111436,8141370957476)⟩,⟨(7992494538074,7998527034230),(7992494538074,7998527034230)⟩,⟨(40562142566589,40575420385469),(40585062236577,40598352918561)⟩⟩
private theorem minor310Cell21Weight26Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (761030963/5000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (46873/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (46873/50000:ℚ))
  have h0 : (((761030963/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (46873/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight26Corner1 : MinorBoxPowers := ⟨⟨(7403276310128,7406069669061),(7403276310128,7406069669061)⟩,⟨(13157275529434,13161811766013),(13157275529434,13161811766013)⟩,⟨(8139268111436,8141370957476),(8139268111436,8141370957476)⟩,⟨(9903845429223,9904167625702),(9903845429223,9904167625702)⟩,⟨(59149635363396,59174215114977),(59182413587403,59207014626864)⟩⟩
private theorem minor310Cell21Weight26Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (761030963/5000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (46873/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (46873/50000:ℚ))
  have h0 : (((761030963/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (46873/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight26Corner2 : MinorBoxPowers := ⟨⟨(13157275529434,13161811766013),(13157275529434,13161811766013)⟩,⟨(7403276310128,7406069669061),(7403276310128,7406069669061)⟩,⟨(8139268111436,8141370957476),(8139268111436,8141370957476)⟩,⟨(9903845429223,9904167625702),(9903845429223,9904167625702)⟩,⟨(59149635363396,59174215114977),(59182413587403,59207014626864)⟩⟩
private theorem minor310Cell21Weight26Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (761030963/5000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (46873/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (46873/50000:ℚ))
  have h0 : (((761030963/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (46873/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight26Corner3 : MinorBoxPowers := ⟨⟨(13157275529434,13161811766013),(13157275529434,13161811766013)⟩,⟨(13157275529434,13161811766013),(13157275529434,13161811766013)⟩,⟨(8139268111436,8141370957476),(8139268111436,8141370957476)⟩,⟨(12263825069063,12272282929779),(12263825069063,12272282929779)⟩,⟨(80490460159895,80529706647076),(80534480635738,80573758884028)⟩⟩
private theorem minor310Cell21Weight26Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (761030963/5000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (46873/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (46873/50000:ℚ))
  have h0 : (((761030963/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (46873/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight26 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(36073/50000:ℚ), (46873/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (761030963/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(36073/50000:ℚ), (46873/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight26Corner0Sound p hp) (minor310Cell21Weight26Corner1Sound p hp) (minor310Cell21Weight26Corner2Sound p hp) (minor310Cell21Weight26Corner3Sound p hp)


private theorem minor310Cell21Weight27First (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (18427/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (18427/50000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (18427/50000 : ℝ)
  have h2 : (⟨(18427/50000:ℚ), (18427/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18427/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (83313822827/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (18427/50000:ℚ) (414909143125,416569114135)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(67308095048807/10000000000000:ℚ), (13493902895171/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (67308095048807,67469514475855)) (right:=powerIntervalFromScaled (91/50:ℚ) (67308095048807,67469514475855)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(67308095048807/10000000000000:ℚ), (6788608358999/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(79692784537787/10000000000000:ℚ), (80648667304909/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(663854629/16000000000:ℚ), (83313822827/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18427/50000:ℚ) (414909143125,416569114135)) (right:=powerIntervalFromScaled (18427/50000:ℚ) (414909143125,416569114135)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(347195970967/2000000000000:ℚ), (872295724999/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(77948193087789/10000000000000:ℚ), (39456343725037/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (77948193087789/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell21Weight27Second (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((18427/50000 : ℝ)^p+(91/50 : ℝ)^p) (18427/50000 : ℝ) := by
  let v0 : ℝ := (18427/50000 : ℝ)
  have h0 : (⟨(18427/50000:ℚ), (18427/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18427/50000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(663854629/16000000000:ℚ), (83313822827/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18427/50000:ℚ) (414909143125,416569114135)) (right:=powerIntervalFromScaled (18427/50000:ℚ) (414909143125,416569114135)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(67308095048807/10000000000000:ℚ), (13493902895171/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (67308095048807,67469514475855)) (right:=powerIntervalFromScaled (91/50:ℚ) (67308095048807,67469514475855)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(16930751047983/2500000000000:ℚ), (6788608358999/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(80184036963247/10000000000000:ℚ), (80648667304909/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(347195970967/2000000000000:ℚ), (872295724999/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(78439445513249/10000000000000:ℚ), (39456343725037/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (78439445513249/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell21Weight27Data : MinorBoxPowers := ⟨⟨(414909143125,416569114135),(414909143125,416569114135)⟩,⟨(414909143125,416569114135),(414909143125,416569114135)⟩,⟨(67308095048807,67469514475855),(67308095048807,67469514475855)⟩,⟨(933184430853,940666347644),(933184430853,940666347644)⟩,⟨(254117711890543,254309946303079),(255154387376425,255347648998715)⟩⟩

private theorem minor310Cell21Weight27 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (18427/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (18427/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(18508477/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (18427/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (18427/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell21Weight27First p hp y hy)
  have boundY : minorWeight p (18427/50000 : ℝ) y (91/50 : ℝ)≤minorWeight p (18427/50000 : ℝ) (18427/50000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (18427/50000 : ℝ) y,minorWeight_swap p (18427/50000 : ℝ) (18427/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(18427/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell21Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell21Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (18427/50000:ℚ)) (RatInterval.point_contains (18427/50000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell21Weight27Data.range (RatInterval.point (18427/50000:ℚ)) (RatInterval.point (18427/50000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((18508477/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell21Weight28First (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (18427/50000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (18427/50000 : ℝ)
  have h2 : (⟨(18427/50000:ℚ), (18427/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18427/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(67308095048807/10000000000000:ℚ), (29987434355933/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (67308095048807,67469514475855)) (right:=powerIntervalFromScaled (109/50:ℚ) (119576400370402,119949737423732)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(67308095048807/10000000000000:ℚ), (59974868711867/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(79692784537787/10000000000000:ℚ), (35625072014849/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(663854629/16000000000:ℚ), (83313822827/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18427/50000:ℚ) (414909143125,416569114135)) (right:=powerIntervalFromScaled (18427/50000:ℚ) (414909143125,416569114135)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(347195970967/2000000000000:ℚ), (872295724999/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(77948193087789/10000000000000:ℚ), (140764308204561/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (77948193087789/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell21Weight28Second (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((18427/50000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (18427/50000 : ℝ)
  have h0 : (⟨(18427/50000:ℚ), (18427/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18427/50000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(663854629/16000000000:ℚ), (83313822827/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18427/50000:ℚ) (414909143125,416569114135)) (right:=powerIntervalFromScaled (18427/50000:ℚ) (414909143125,416569114135)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(663854629/16000000000:ℚ), (416569114137/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(24562621273/500000000000:ℚ), (98976821519/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(67308095048807/10000000000000:ℚ), (13493902895171/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (67308095048807,67469514475855)) (right:=powerIntervalFromScaled (91/50:ℚ) (67308095048807,67469514475855)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(17601066855263/625000000000:ℚ), (282562326624881/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-282071074199421/10000000000000:ℚ), (-281122185576613/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-281122185576613/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell21Weight28Data : MinorBoxPowers := ⟨⟨(414909143125,416569114135),(414909143125,416569114135)⟩,⟨(67308095048807,67469514475855),(67308095048807,67469514475855)⟩,⟨(0,2),(0,2)⟩,⟨(6222265685210,6232213561994),(6222265685210,6232213561994)⟩,⟨(251514376931626,251704036151305),(252536312654918,252726982015090)⟩⟩

private theorem minor310Cell21Weight28 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (18427/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (18427/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(15486723/625000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (18427/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell21Weight28First p hp y hy)
  have boundY : minorWeight p (18427/50000 : ℝ) y (0 : ℝ)≤minorWeight p (18427/50000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (18427/50000 : ℝ) y,minorWeight_swap p (18427/50000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(18427/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell21Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell21Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (18427/50000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell21Weight28Data.range (RatInterval.point (18427/50000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((15486723/625000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell21Weight29Corner0 : MinorBoxPowers := ⟨⟨(6714308039129,6717664720362),(6714308039129,6717664720362)⟩,⟨(6714308039129,6717664720362),(6714308039129,6717664720362)⟩,⟨(33259522306692,33309773586077),(33259522306692,33309773586077)⟩,⟨(7431302334705,7438734447792),(7431302334705,7438734447792)⟩,⟨(134349228254053,134430832270471),(134625702771817,134707539447798)⟩⟩
private theorem minor310Cell21Weight29Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (468394513/10000000000 : ℝ)≤minorWeight p (44127/50000 : ℝ) (44127/50000 : ℝ) (72927/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (44127/50000:ℚ))
    (RatInterval.point_contains (44127/50000:ℚ)) (RatInterval.point_contains (72927/50000:ℚ))
  have h0 : (((468394513/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight29Corner0.range
    (RatInterval.point (44127/50000:ℚ)) (RatInterval.point (44127/50000:ℚ))
    (RatInterval.point (72927/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight29Corner1 : MinorBoxPowers := ⟨⟨(6714308039129,6717664720362),(6714308039129,6717664720362)⟩,⟨(33259522306692,33309773586077),(33259522306692,33309773586077)⟩,⟨(33259522306692,33309773586077),(33259522306692,33309773586077)⟩,⟨(13484313685437,13497938899956),(13484313685437,13497938899956)⟩,⟨(286971256894495,287196505978058),(287657732685011,287883681369531)⟩⟩
private theorem minor310Cell21Weight29Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (468394513/10000000000 : ℝ)≤minorWeight p (44127/50000 : ℝ) (72927/50000 : ℝ) (72927/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (44127/50000:ℚ))
    (RatInterval.point_contains (72927/50000:ℚ)) (RatInterval.point_contains (72927/50000:ℚ))
  have h0 : (((468394513/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight29Corner1.range
    (RatInterval.point (44127/50000:ℚ)) (RatInterval.point (72927/50000:ℚ))
    (RatInterval.point (72927/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight29Corner2 : MinorBoxPowers := ⟨⟨(33259522306692,33309773586077),(33259522306692,33309773586077)⟩,⟨(6714308039129,6717664720362),(6714308039129,6717664720362)⟩,⟨(33259522306692,33309773586077),(33259522306692,33309773586077)⟩,⟨(13484313685437,13497938899956),(13484313685437,13497938899956)⟩,⟨(286971256894495,287196505978058),(287657732685011,287883681369531)⟩⟩
private theorem minor310Cell21Weight29Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (468394513/10000000000 : ℝ)≤minorWeight p (72927/50000 : ℝ) (44127/50000 : ℝ) (72927/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (72927/50000:ℚ))
    (RatInterval.point_contains (44127/50000:ℚ)) (RatInterval.point_contains (72927/50000:ℚ))
  have h0 : (((468394513/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight29Corner2.range
    (RatInterval.point (72927/50000:ℚ)) (RatInterval.point (44127/50000:ℚ))
    (RatInterval.point (72927/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight29Corner3 : MinorBoxPowers := ⟨⟨(33259522306692,33309773586077),(33259522306692,33309773586077)⟩,⟨(33259522306692,33309773586077),(33259522306692,33309773586077)⟩,⟨(33259522306692,33309773586077),(33259522306692,33309773586077)⟩,⟨(24443232493841,24517150068841),(24443232493841,24517150068841)⟩,⟨(483399881696504,483838280533007),(484631857144034,485071661855525)⟩⟩
private theorem minor310Cell21Weight29Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (468394513/10000000000 : ℝ)≤minorWeight p (72927/50000 : ℝ) (72927/50000 : ℝ) (72927/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (72927/50000:ℚ))
    (RatInterval.point_contains (72927/50000:ℚ)) (RatInterval.point_contains (72927/50000:ℚ))
  have h0 : (((468394513/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight29Corner3.range
    (RatInterval.point (72927/50000:ℚ)) (RatInterval.point (72927/50000:ℚ))
    (RatInterval.point (72927/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight29 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(44127/50000:ℚ), (72927/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44127/50000:ℚ), (72927/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44127/50000:ℚ), (72927/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (468394513/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(44127/50000:ℚ), (72927/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight29Corner0Sound p hp) (minor310Cell21Weight29Corner1Sound p hp) (minor310Cell21Weight29Corner2Sound p hp) (minor310Cell21Weight29Corner3Sound p hp)


private def minor310Cell21Weight30Corner0 : MinorBoxPowers := ⟨⟨(3278090794981,3282681375227),(3278090794981,3282681375227)⟩,⟨(7021207961055,7024324146602),(7021207961055,7024324146602)⟩,⟨(13742492012653,13747981603676),(13742492012653,13747981603676)⟩,⟨(5784464623976,5795135969188),(5784464623976,5795135969188)⟩,⟨(43881679935789,43896851479197),(43922295423639,43937490510401)⟩⟩
private theorem minor310Cell21Weight30Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (558001157/5000000000 : ℝ)≤minorWeight p (105719/150000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (105719/150000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((558001157/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight30Corner0.range
    (RatInterval.point (105719/150000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight30Corner1 : MinorBoxPowers := ⟨⟨(3278090794981,3282681375227),(3278090794981,3282681375227)⟩,⟨(13742492012653,13747981603676),(13742492012653,13747981603676)⟩,⟨(13742492012653,13747981603676),(13742492012653,13747981603676)⟩,⟨(7430393088193,7437827356246),(7430393088193,7437827356246)⟩,⟨(66494206967567,66523658681288),(66550955008585,66580445132940)⟩⟩
private theorem minor310Cell21Weight30Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (558001157/5000000000 : ℝ)≤minorWeight p (105719/150000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (105719/150000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((558001157/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight30Corner1.range
    (RatInterval.point (105719/150000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight30Corner2 : MinorBoxPowers := ⟨⟨(8609621048270,8611238391506),(8609621048270,8611238391506)⟩,⟨(7021207961055,7024324146602),(7021207961055,7024324146602)⟩,⟨(13742492012653,13747981603676),(13742492012653,13747981603676)⟩,⟨(8289679393389,8294916490266),(8289679393389,8294916490266)⟩,⟨(61508611579441,61534734078453),(61544707457064,61570853728908)⟩⟩
private theorem minor310Cell21Weight30Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (558001157/5000000000 : ℝ)≤minorWeight p (143119/150000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (143119/150000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((558001157/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight30Corner2.range
    (RatInterval.point (143119/150000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight30Corner3 : MinorBoxPowers := ⟨⟨(8609621048270,8611238391506),(8609621048270,8611238391506)⟩,⟨(13742492012653,13747981603676),(13742492012653,13747981603676)⟩,⟨(13742492012653,13747981603676),(13742492012653,13747981603676)⟩,⟨(10646196589189,10648448987428),(10646196589189,10648448987428)⟩,⟨(87057961003574,87102006606078),(87109189119469,87153272623566)⟩⟩
private theorem minor310Cell21Weight30Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (558001157/5000000000 : ℝ)≤minorWeight p (143119/150000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (143119/150000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((558001157/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight30Corner3.range
    (RatInterval.point (143119/150000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight30 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(105719/150000:ℚ), (143119/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (558001157/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight30Corner0Sound p hp) (minor310Cell21Weight30Corner1Sound p hp) (minor310Cell21Weight30Corner2Sound p hp) (minor310Cell21Weight30Corner3Sound p hp)


private def minor310Cell21Weight31Corner0 : MinorBoxPowers := ⟨⟨(7021207961055,7024324146602),(7021207961055,7024324146602)⟩,⟨(7021207961055,7024324146602),(7021207961055,7024324146602)⟩,⟨(8609621048270,8611238391506),(8609621048270,8611238391506)⟩,⟨(7683012360942,7689833695719),(7683012360942,7689833695719)⟩,⟨(39690435200715,39703226059153),(39713626416126,39726430172291)⟩⟩
private theorem minor310Cell21Weight31Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1453443569/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (143119/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (143119/150000:ℚ))
  have h0 : (((1453443569/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (143119/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight31Corner1 : MinorBoxPowers := ⟨⟨(7021207961055,7024324146602),(7021207961055,7024324146602)⟩,⟨(13742492012653,13747981603676),(13742492012653,13747981603676)⟩,⟨(8609621048270,8611238391506),(8609621048270,8611238391506)⟩,⟨(9869159145104,9869596801715),(9869159145104,9869596801715)⟩,⟨(61508611579441,61534734078453),(61544707457064,61570853728908)⟩⟩
private theorem minor310Cell21Weight31Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1453443569/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (143119/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (143119/150000:ℚ))
  have h0 : (((1453443569/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (143119/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight31Corner2 : MinorBoxPowers := ⟨⟨(13742492012653,13747981603676),(13742492012653,13747981603676)⟩,⟨(7021207961055,7024324146602),(7021207961055,7024324146602)⟩,⟨(8609621048270,8611238391506),(8609621048270,8611238391506)⟩,⟨(9869159145104,9869596801715),(9869159145104,9869596801715)⟩,⟨(61508611579441,61534734078453),(61544707457064,61570853728908)⟩⟩
private theorem minor310Cell21Weight31Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1453443569/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (143119/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (143119/150000:ℚ))
  have h0 : (((1453443569/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (143119/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight31Corner3 : MinorBoxPowers := ⟨⟨(13742492012653,13747981603676),(13742492012653,13747981603676)⟩,⟨(13742492012653,13747981603676),(13742492012653,13747981603676)⟩,⟨(8609621048270,8611238391506),(8609621048270,8611238391506)⟩,⟨(12667236364634,12677358522364),(12667236364634,12677358522364)⟩,⟨(87057961003574,87102006606078),(87109189119469,87153272623566)⟩⟩
private theorem minor310Cell21Weight31Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1453443569/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (143119/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (143119/150000:ℚ))
  have h0 : (((1453443569/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (143119/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight31 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(105719/150000:ℚ), (143119/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1453443569/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(105719/150000:ℚ), (143119/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight31Corner0Sound p hp) (minor310Cell21Weight31Corner1Sound p hp) (minor310Cell21Weight31Corner2Sound p hp) (minor310Cell21Weight31Corner3Sound p hp)


private theorem minor310Cell21Weight32First (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (60031/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (60031/150000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (60031/150000 : ℝ)
  have h2 : (⟨(60031/150000:ℚ), (60031/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (60031/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (541593285247/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (60031/150000:ℚ) (539613005809,541593285247)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(3989918897943/625000000000:ℚ), (63987547178043/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63838702367088,63987547178043)) (right:=powerIntervalFromScaled (179/100:ℚ) (63838702367088,63987547178043)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3989918897943/625000000000:ℚ), (6452914046329/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(9448127950329/1250000000000:ℚ), (76660618870389/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(539613005809/10000000000000:ℚ), (541593285247/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (60031/150000:ℚ) (539613005809,541593285247)) (right:=powerIntervalFromScaled (60031/150000:ℚ) (539613005809,541593285247)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(141108801019/625000000000:ℚ), (453638535723/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(73316830924017/10000000000000:ℚ), (14880575610817/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (73316830924017/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell21Weight32Second (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((60031/150000 : ℝ)^p+(179/100 : ℝ)^p) (60031/150000 : ℝ) := by
  let v0 : ℝ := (60031/150000 : ℝ)
  have h0 : (⟨(60031/150000:ℚ), (60031/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (60031/150000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(539613005809/10000000000000:ℚ), (541593285247/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (60031/150000:ℚ) (539613005809,541593285247)) (right:=powerIntervalFromScaled (60031/150000:ℚ) (539613005809,541593285247)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(3989918897943/625000000000:ℚ), (63987547178043/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63838702367088,63987547178043)) (right:=powerIntervalFromScaled (179/100:ℚ) (63838702367088,63987547178043)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(64378315372897/10000000000000:ℚ), (6452914046329/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7622392540151/1000000000000:ℚ), (76660618870389/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(141108801019/625000000000:ℚ), (453638535723/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(14791146544579/2000000000000:ℚ), (14880575610817/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (14791146544579/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell21Weight32Data : MinorBoxPowers := ⟨⟨(539613005809,541593285247),(539613005809,541593285247)⟩,⟨(539613005809,541593285247),(539613005809,541593285247)⟩,⟨(63838702367088,63987547178043),(63838702367088,63987547178043)⟩,⟨(1135082796850,1143429169401),(1135082796850,1143429169401)⟩,⟨(234201489448808,234374186551467),(235131640398324,235305241385522)⟩⟩

private theorem minor310Cell21Weight32 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (60031/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (60031/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(6102807/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (60031/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (60031/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell21Weight32First p hp y hy)
  have boundY : minorWeight p (60031/150000 : ℝ) y (179/100 : ℝ)≤minorWeight p (60031/150000 : ℝ) (60031/150000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (60031/150000 : ℝ) y,minorWeight_swap p (60031/150000 : ℝ) (60031/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(60031/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell21Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell21Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (60031/150000:ℚ)) (RatInterval.point_contains (60031/150000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell21Weight32Data.range (RatInterval.point (60031/150000:ℚ)) (RatInterval.point (60031/150000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((6102807/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell21Weight33First (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (60031/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (60031/150000 : ℝ)
  have h2 : (⟨(60031/150000:ℚ), (60031/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (60031/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(3989918897943/625000000000:ℚ), (7830736056631/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63838702367088,63987547178043)) (right:=powerIntervalFromScaled (221/100:ℚ) (124894984779780,125291776906096)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3989918897943/625000000000:ℚ), (62645888453049/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(9448127950329/1250000000000:ℚ), (29769326192889/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(539613005809/10000000000000:ℚ), (541593285247/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (60031/150000:ℚ) (539613005809,541593285247)) (right:=powerIntervalFromScaled (60031/150000:ℚ) (539613005809,541593285247)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(141108801019/625000000000:ℚ), (453638535723/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(73316830924017/10000000000000:ℚ), (146588890148141/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (73316830924017/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell21Weight33Second (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((60031/150000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (60031/150000 : ℝ)
  have h0 : (⟨(60031/150000:ℚ), (60031/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (60031/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(539613005809/10000000000000:ℚ), (541593285247/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (60031/150000:ℚ) (539613005809,541593285247)) (right:=powerIntervalFromScaled (60031/150000:ℚ) (539613005809,541593285247)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(539613005809/10000000000000:ℚ), (541593285249/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(638901798877/10000000000000:ℚ), (160853205719/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(3989918897943/625000000000:ℚ), (63987547178043/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63838702367088,63987547178043)) (right:=powerIntervalFromScaled (179/100:ℚ) (63838702367088,63987547178043)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(33387641337987/1250000000000:ℚ), (53595969516329/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-16708809111423/625000000000:ℚ), (-13322885894051/500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-13322885894051/500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell21Weight33Data : MinorBoxPowers := ⟨⟨(539613005809,541593285247),(539613005809,541593285247)⟩,⟨(63838702367088,63987547178043),(63838702367088,63987547178043)⟩,⟨(0,2),(0,2)⟩,⟨(6728266290973,6737249366174),(6728266290973,6737249366174)⟩,⟨(230928791555056,231098315270564),(231841643290251,232012051072096)⟩⟩

private theorem minor310Cell21Weight33 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (60031/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (60031/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(291745751/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (60031/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell21Weight33First p hp y hy)
  have boundY : minorWeight p (60031/150000 : ℝ) y (0 : ℝ)≤minorWeight p (60031/150000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (60031/150000 : ℝ) y,minorWeight_swap p (60031/150000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(60031/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell21Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell21Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (60031/150000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell21Weight33Data.range (RatInterval.point (60031/150000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((291745751/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell21Weight34Corner0 : MinorBoxPowers := ⟨⟨(5646558334469,5650609005782),(5646558334469,5650609005782)⟩,⟨(5646558334469,5650609005782),(5646558334469,5650609005782)⟩,⟨(36767668214525,36827859069789),(36767668214525,36827859069789)⟩,⟨(6531392110972,6540766321112),(6531392110972,6540766321112)⟩,⟨(141075443133753,141162744541675),(141413572326193,141501162155104)⟩⟩
private theorem minor310Cell21Weight34Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (399543441/10000000000 : ℝ)≤minorWeight p (125381/150000 : ℝ) (125381/150000 : ℝ) (225781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (125381/150000:ℚ))
    (RatInterval.point_contains (125381/150000:ℚ)) (RatInterval.point_contains (225781/150000:ℚ))
  have h0 : (((399543441/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight34Corner0.range
    (RatInterval.point (125381/150000:ℚ)) (RatInterval.point (125381/150000:ℚ))
    (RatInterval.point (225781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight34Corner1 : MinorBoxPowers := ⟨⟨(5646558334469,5650609005782),(5646558334469,5650609005782)⟩,⟨(36767668214525,36827859069789),(36767668214525,36827859069789)⟩,⟨(36767668214525,36827859069789),(36767668214525,36827859069789)⟩,⟨(13124662321752,13136724281675),(13124662321752,13136724281675)⟩,⟨(327355792759323,327622822931760),(328223555440665,328491496726536)⟩⟩
private theorem minor310Cell21Weight34Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (399543441/10000000000 : ℝ)≤minorWeight p (125381/150000 : ℝ) (225781/150000 : ℝ) (225781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (125381/150000:ℚ))
    (RatInterval.point_contains (225781/150000:ℚ)) (RatInterval.point_contains (225781/150000:ℚ))
  have h0 : (((399543441/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight34Corner1.range
    (RatInterval.point (125381/150000:ℚ)) (RatInterval.point (225781/150000:ℚ))
    (RatInterval.point (225781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight34Corner2 : MinorBoxPowers := ⟨⟨(36767668214525,36827859069789),(36767668214525,36827859069789)⟩,⟨(5646558334469,5650609005782),(5646558334469,5650609005782)⟩,⟨(36767668214525,36827859069789),(36767668214525,36827859069789)⟩,⟨(13124662321752,13136724281675),(13124662321752,13136724281675)⟩,⟨(327355792759323,327622822931760),(328223555440665,328491496726536)⟩⟩
private theorem minor310Cell21Weight34Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (399543441/10000000000 : ℝ)≤minorWeight p (225781/150000 : ℝ) (125381/150000 : ℝ) (225781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (225781/150000:ℚ))
    (RatInterval.point_contains (125381/150000:ℚ)) (RatInterval.point_contains (225781/150000:ℚ))
  have h0 : (((399543441/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight34Corner2.range
    (RatInterval.point (225781/150000:ℚ)) (RatInterval.point (125381/150000:ℚ))
    (RatInterval.point (225781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight34Corner3 : MinorBoxPowers := ⟨⟨(36767668214525,36827859069789),(36767668214525,36827859069789)⟩,⟨(36767668214525,36827859069789),(36767668214525,36827859069789)⟩,⟨(36767668214525,36827859069789),(36767668214525,36827859069789)⟩,⟨(26335868398795,26422165737497),(26335868398795,26422165737497)⟩,⟨(572438601457437,572980391611788),(574019399947933,574563056617161)⟩⟩
private theorem minor310Cell21Weight34Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (399543441/10000000000 : ℝ)≤minorWeight p (225781/150000 : ℝ) (225781/150000 : ℝ) (225781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (225781/150000:ℚ))
    (RatInterval.point_contains (225781/150000:ℚ)) (RatInterval.point_contains (225781/150000:ℚ))
  have h0 : (((399543441/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight34Corner3.range
    (RatInterval.point (225781/150000:ℚ)) (RatInterval.point (225781/150000:ℚ))
    (RatInterval.point (225781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight34 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(125381/150000:ℚ), (225781/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(125381/150000:ℚ), (225781/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(125381/150000:ℚ), (225781/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (399543441/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(125381/150000:ℚ), (225781/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight34Corner0Sound p hp) (minor310Cell21Weight34Corner1Sound p hp) (minor310Cell21Weight34Corner2Sound p hp) (minor310Cell21Weight34Corner3Sound p hp)


private def minor310Cell21Weight35Corner0 : MinorBoxPowers := ⟨⟨(3037293925447,3041838469382),(3037293925447,3041838469382)⟩,⟨(6652896372751,6656299091337),(6652896372751,6656299091337)⟩,⟨(14345318140886,14351822559233),(14345318140886,14351822559233)⟩,⟨(5510556501227,5521624328198),(5510556501227,5521624328198)⟩,⟨(43862349676735,43877510018166),(43906821602089,43922007718191)⟩⟩
private theorem minor310Cell21Weight35Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (209243939/2000000000 : ℝ)≤minorWeight p (103219/150000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (103219/150000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((209243939/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight35Corner0.range
    (RatInterval.point (103219/150000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight35Corner1 : MinorBoxPowers := ⟨⟨(3037293925447,3041838469382),(3037293925447,3041838469382)⟩,⟨(14345318140886,14351822559233),(14345318140886,14351822559233)⟩,⟨(14345318140886,14351822559233),(14345318140886,14351822559233)⟩,⟨(7338732471966,7346382055051),(7338732471966,7346382055051)⟩,⟨(70047961133344,70079839722638),(70113309745396,70145233363149)⟩⟩
private theorem minor310Cell21Weight35Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (209243939/2000000000 : ℝ)≤minorWeight p (103219/150000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (103219/150000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((209243939/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight35Corner1.range
    (RatInterval.point (103219/150000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight35Corner2 : MinorBoxPowers := ⟨⟨(9098298714263,9099377533379),(9098298714263,9099377533379)⟩,⟨(6652896372751,6656299091337),(6652896372751,6656299091337)⟩,⟨(14345318140886,14351822559233),(14345318140886,14351822559233)⟩,⟨(8293770915202,8298996808682),(8293770915202,8298996808682)⟩,⟨(64083263732979,64111094158590),(64122705840009,64150562620710)⟩⟩
private theorem minor310Cell21Weight35Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (209243939/2000000000 : ℝ)≤minorWeight p (145619/150000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (145619/150000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((209243939/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight35Corner2.range
    (RatInterval.point (145619/150000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight35Corner3 : MinorBoxPowers := ⟨⟨(9098298714263,9099377533379),(9098298714263,9099377533379)⟩,⟨(14345318140886,14351822559233),(14345318140886,14351822559233)⟩,⟨(14345318140886,14351822559233),(14345318140886,14351822559233)⟩,⟨(11041606166299,11045302941165),(11041606166299,11045302941165)⟩,⟨(94058096464673,94107384834014),(94117220658922,94166553841706)⟩⟩
private theorem minor310Cell21Weight35Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (209243939/2000000000 : ℝ)≤minorWeight p (145619/150000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (145619/150000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((209243939/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight35Corner3.range
    (RatInterval.point (145619/150000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight35 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(103219/150000:ℚ), (145619/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (209243939/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight35Corner0Sound p hp) (minor310Cell21Weight35Corner1Sound p hp) (minor310Cell21Weight35Corner2Sound p hp) (minor310Cell21Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell21Weight36Corner0 : MinorBoxPowers := ⟨⟨(6652896372751,6656299091337),(6652896372751,6656299091337)⟩,⟨(6652896372751,6656299091337),(6652896372751,6656299091337)⟩,⟨(9098298714263,9099377533379),(9098298714263,9099377533379)⟩,⟨(7380585727156,7388137469218),(7380585727156,7388137469218)⟩,⟨(38960744202120,38973130873269),(38983862321365,38996261749290)⟩⟩
private theorem minor310Cell21Weight36Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1388838031/10000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (145619/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (145619/150000:ℚ))
  have h0 : (((1388838031/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (145619/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight36Corner1 : MinorBoxPowers := ⟨⟨(6652896372751,6656299091337),(6652896372751,6656299091337)⟩,⟨(14345318140886,14351822559233),(14345318140886,14351822559233)⟩,⟨(9098298714263,9099377533379),(9098298714263,9099377533379)⟩,⟨(9829160471533,9829730763633),(9829160471533,9829730763633)⟩,⟨(64083263732979,64111094158590),(64122705840009,64150562620710)⟩⟩
private theorem minor310Cell21Weight36Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1388838031/10000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (145619/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (145619/150000:ℚ))
  have h0 : (((1388838031/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (145619/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight36Corner2 : MinorBoxPowers := ⟨⟨(14345318140886,14351822559233),(14345318140886,14351822559233)⟩,⟨(6652896372751,6656299091337),(6652896372751,6656299091337)⟩,⟨(9098298714263,9099377533379),(9098298714263,9099377533379)⟩,⟨(9829160471533,9829730763633),(9829160471533,9829730763633)⟩,⟨(64083263732979,64111094158590),(64122705840009,64150562620710)⟩⟩
private theorem minor310Cell21Weight36Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1388838031/10000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (145619/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (145619/150000:ℚ))
  have h0 : (((1388838031/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (145619/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight36Corner3 : MinorBoxPowers := ⟨⟨(14345318140886,14351822559233),(14345318140886,14351822559233)⟩,⟨(14345318140886,14351822559233),(14345318140886,14351822559233)⟩,⟨(9098298714263,9099377533379),(9098298714263,9099377533379)⟩,⟨(13078209127547,13090071594142),(13078209127547,13090071594142)⟩,⟨(94058096464673,94107384834014),(94117220658922,94166553841706)⟩⟩
private theorem minor310Cell21Weight36Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1388838031/10000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (145619/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (145619/150000:ℚ))
  have h0 : (((1388838031/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (145619/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight36 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(103219/150000:ℚ), (145619/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1388838031/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(103219/150000:ℚ), (145619/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight36Corner0Sound p hp) (minor310Cell21Weight36Corner1Sound p hp) (minor310Cell21Weight36Corner2Sound p hp) (minor310Cell21Weight36Corner3Sound p hp)


private theorem minor310Cell21Weight37First (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (64781/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (64781/150000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (64781/150000 : ℝ)
  have h2 : (⟨(64781/150000:ℚ), (64781/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (64781/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (345099830509/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (64781/150000:ℚ) (687885519318,690199661018)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(60494004503437/10000000000000:ℚ), (15157737916443/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60494004503437,60630951665772)) (right:=powerIntervalFromScaled (44/25:ℚ) (60494004503437,60630951665772)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(60494004503437/10000000000000:ℚ), (6132115132679/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(71624901332069/10000000000000:ℚ), (72849527776227/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(343942759659/5000000000000:ℚ), (345099830509/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (64781/150000:ℚ) (687885519318,690199661018)) (right:=powerIntervalFromScaled (64781/150000:ℚ) (687885519318,690199661018)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1439056506413/5000000000000:ℚ), (361319522543/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(2749373806069/400000000000:ℚ), (69971414763401/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (2749373806069/400000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell21Weight37Second (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((64781/150000 : ℝ)^p+(44/25 : ℝ)^p) (64781/150000 : ℝ) := by
  let v0 : ℝ := (64781/150000 : ℝ)
  have h0 : (⟨(64781/150000:ℚ), (64781/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (64781/150000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(343942759659/5000000000000:ℚ), (345099830509/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (64781/150000:ℚ) (687885519318,690199661018)) (right:=powerIntervalFromScaled (64781/150000:ℚ) (687885519318,690199661018)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(60494004503437/10000000000000:ℚ), (15157737916443/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60494004503437,60630951665772)) (right:=powerIntervalFromScaled (44/25:ℚ) (60494004503437,60630951665772)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(12236378004551/2000000000000:ℚ), (6132115132679/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(72439357786941/10000000000000:ℚ), (72849527776227/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1439056506413/5000000000000:ℚ), (361319522543/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(69548801606597/10000000000000:ℚ), (69971414763401/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (69548801606597/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell21Weight37Data : MinorBoxPowers := ⟨⟨(687885519318,690199661018),(687885519318,690199661018)⟩,⟨(687885519318,690199661018),(687885519318,690199661018)⟩,⟨(60494004503437,60630951665772),(60494004503437,60630951665772)⟩,⟨(1360212556361,1369379835493),(1360212556361,1369379835493)⟩,⟨(215961898808933,216117050511730),(216795707853356,216951653991530)⟩⟩

private theorem minor310Cell21Weight37 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (64781/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (64781/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(158521/25000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (64781/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (64781/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell21Weight37First p hp y hy)
  have boundY : minorWeight p (64781/150000 : ℝ) y (44/25 : ℝ)≤minorWeight p (64781/150000 : ℝ) (64781/150000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (64781/150000 : ℝ) y,minorWeight_swap p (64781/150000 : ℝ) (64781/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(64781/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell21Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell21Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (64781/150000:ℚ)) (RatInterval.point_contains (64781/150000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell21Weight37Data.range (RatInterval.point (64781/150000:ℚ)) (RatInterval.point (64781/150000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((158521/25000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell21Weight38First (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (64781/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (64781/150000 : ℝ)
  have h2 : (⟨(64781/150000:ℚ), (64781/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (64781/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(60494004503437/10000000000000:ℚ), (130794861538541/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60494004503437,60630951665772)) (right:=powerIntervalFromScaled (56/25:ℚ) (130373609765785,130794861538541)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(60494004503437/10000000000000:ℚ), (130794861538543/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(71624901332069/10000000000000:ℚ), (15538429550779/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(343942759659/5000000000000:ℚ), (345099830509/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (64781/150000:ℚ) (687885519318,690199661018)) (right:=powerIntervalFromScaled (64781/150000:ℚ) (687885519318,690199661018)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1439056506413/5000000000000:ℚ), (361319522543/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(2749373806069/400000000000:ℚ), (38126545623741/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (2749373806069/400000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell21Weight38Second (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((64781/150000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (64781/150000 : ℝ)
  have h0 : (⟨(64781/150000:ℚ), (64781/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (64781/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(343942759659/5000000000000:ℚ), (345099830509/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (64781/150000:ℚ) (687885519318,690199661018)) (right:=powerIntervalFromScaled (64781/150000:ℚ) (687885519318,690199661018)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(343942759659/5000000000000:ℚ), (34509983051/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(101807056859/1250000000000:ℚ), (204989299323/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(60494004503437/10000000000000:ℚ), (15157737916443/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60494004503437,60630951665772)) (right:=powerIntervalFromScaled (44/25:ℚ) (60494004503437,60630951665772)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(12655345742119/500000000000:ℚ), (126961212788127/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-126553984560691/5000000000000:ℚ), (-7883967426409/312500000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-7883967426409/312500000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell21Weight38Data : MinorBoxPowers := ⟨⟨(687885519318,690199661018),(687885519318,690199661018)⟩,⟨(60494004503437,60630951665772),(60494004503437,60630951665772)⟩,⟨(0,2),(0,2)⟩,⟨(7218923493305,7226848707053),(7218923493305,7226848707053)⟩,⟨(211929225303268,212080545444473),(212743135870158,212895227896564)⟩⟩

private theorem minor310Cell21Weight38 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (64781/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (64781/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(85250733/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (64781/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell21Weight38First p hp y hy)
  have boundY : minorWeight p (64781/150000 : ℝ) y (0 : ℝ)≤minorWeight p (64781/150000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (64781/150000 : ℝ) y,minorWeight_swap p (64781/150000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(64781/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell21Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell21Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (64781/150000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell21Weight38Data.range (RatInterval.point (64781/150000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((85250733/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell21Weight39Corner0 : MinorBoxPowers := ⟨⟨(4701582873882,4706036949871),(4701582873882,4706036949871)⟩,⟨(4701582873882,4706036949871),(4701582873882,4706036949871)⟩,⟨(40521579474157,40592873025170),(40521579474157,40592873025170)⟩,⟨(5698036286725,5708837546211),(5698036286725,5708837546211)⟩,⟨(150422016911676,150517359122502),(150829639047108,150925335087906)⟩⟩
private theorem minor310Cell21Weight39Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (169150353/5000000000 : ℝ)≤minorWeight p (118381/150000 : ℝ) (118381/150000 : ℝ) (232781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (118381/150000:ℚ))
    (RatInterval.point_contains (118381/150000:ℚ)) (RatInterval.point_contains (232781/150000:ℚ))
  have h0 : (((169150353/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight39Corner0.range
    (RatInterval.point (118381/150000:ℚ)) (RatInterval.point (118381/150000:ℚ))
    (RatInterval.point (232781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight39Corner1 : MinorBoxPowers := ⟨⟨(4701582873882,4706036949871),(4701582873882,4706036949871)⟩,⟨(40521579474157,40592873025170),(40521579474157,40592873025170)⟩,⟨(40521579474157,40592873025170),(40521579474157,40592873025170)⟩,⟨(12712988864297,12723302554758),(12712988864297,12723302554758)⟩,⟨(374388230207213,374705383043785),(375471279983342,375789604026616)⟩⟩
private theorem minor310Cell21Weight39Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (169150353/5000000000 : ℝ)≤minorWeight p (118381/150000 : ℝ) (232781/150000 : ℝ) (232781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (118381/150000:ℚ))
    (RatInterval.point_contains (232781/150000:ℚ)) (RatInterval.point_contains (232781/150000:ℚ))
  have h0 : (((169150353/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight39Corner1.range
    (RatInterval.point (118381/150000:ℚ)) (RatInterval.point (232781/150000:ℚ))
    (RatInterval.point (232781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight39Corner2 : MinorBoxPowers := ⟨⟨(40521579474157,40592873025170),(40521579474157,40592873025170)⟩,⟨(4701582873882,4706036949871),(4701582873882,4706036949871)⟩,⟨(40521579474157,40592873025170),(40521579474157,40592873025170)⟩,⟨(12712988864297,12723302554758),(12712988864297,12723302554758)⟩,⟨(374388230207213,374705383043785),(375471279983342,375789604026616)⟩⟩
private theorem minor310Cell21Weight39Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (169150353/5000000000 : ℝ)≤minorWeight p (232781/150000 : ℝ) (118381/150000 : ℝ) (232781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (232781/150000:ℚ))
    (RatInterval.point_contains (118381/150000:ℚ)) (RatInterval.point_contains (232781/150000:ℚ))
  have h0 : (((169150353/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight39Corner2.range
    (RatInterval.point (232781/150000:ℚ)) (RatInterval.point (118381/150000:ℚ))
    (RatInterval.point (232781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight39Corner3 : MinorBoxPowers := ⟨⟨(40521579474157,40592873025170),(40521579474157,40592873025170)⟩,⟨(40521579474157,40592873025170),(40521579474157,40592873025170)⟩,⟨(40521579474157,40592873025170),(40521579474157,40592873025170)⟩,⟨(28310507096330,28410213581293),(28310507096330,28410213581293)⟩,⟨(674387216101991,675051356846510),(676388803645742,677055384568272)⟩⟩
private theorem minor310Cell21Weight39Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (169150353/5000000000 : ℝ)≤minorWeight p (232781/150000 : ℝ) (232781/150000 : ℝ) (232781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (232781/150000:ℚ))
    (RatInterval.point_contains (232781/150000:ℚ)) (RatInterval.point_contains (232781/150000:ℚ))
  have h0 : (((169150353/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight39Corner3.range
    (RatInterval.point (232781/150000:ℚ)) (RatInterval.point (232781/150000:ℚ))
    (RatInterval.point (232781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight39 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(118381/150000:ℚ), (232781/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(118381/150000:ℚ), (232781/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(118381/150000:ℚ), (232781/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (169150353/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(118381/150000:ℚ), (232781/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight39Corner0Sound p hp) (minor310Cell21Weight39Corner1Sound p hp) (minor310Cell21Weight39Corner2Sound p hp) (minor310Cell21Weight39Corner3Sound p hp)


private def minor310Cell21Weight40Corner0 : MinorBoxPowers := ⟨⟨(2808925533019,2813404289377),(2808925533019,2813404289377)⟩,⟨(6298068075568,6301722664228),(6298068075568,6301722664228)⟩,⟨(14966037293936,14973619970111),(14966037293936,14973619970111)⟩,⟨(5244149563020,5255559100655),(5244149563020,5255559100655)⟩,⟨(43977854945921,43993082252789),(44026270236827,44041525634099)⟩⟩
private theorem minor310Cell21Weight40Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (24475073/250000000 : ℝ)≤minorWeight p (33573/50000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (33573/50000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((24475073/250000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight40Corner0.range
    (RatInterval.point (33573/50000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight40Corner1 : MinorBoxPowers := ⟨⟨(2808925533019,2813404289377),(2808925533019,2813404289377)⟩,⟨(14966037293936,14973619970111),(14966037293936,14973619970111)⟩,⟨(14966037293936,14973619970111),(14966037293936,14973619970111)⟩,⟨(7241608084032,7249481619250),(7241608084032,7249481619250)⟩,⟨(73859910255997,73894438884901),(73934637327459,73969218373935)⟩⟩
private theorem minor310Cell21Weight40Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (24475073/250000000 : ℝ)≤minorWeight p (33573/50000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (33573/50000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((24475073/250000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight40Corner1.range
    (RatInterval.point (33573/50000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight40Corner2 : MinorBoxPowers := ⟨⟨(9605682001353,9606166881116),(9605682001353,9606166881116)⟩,⟨(6298068075568,6301722664228),(6298068075568,6301722664228)⟩,⟨(14966037293936,14973619970111),(14966037293936,14973619970111)⟩,⟨(8292095901426,8297326382244),(8292095901426,8297326382244)⟩,⟨(66883543539591,66913259007957),(66926367685725,66956112197569)⟩⟩
private theorem minor310Cell21Weight40Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (24475073/250000000 : ℝ)≤minorWeight p (49373/50000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (49373/50000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((24475073/250000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight40Corner2.range
    (RatInterval.point (49373/50000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight40Corner3 : MinorBoxPowers := ⟨⟨(9605682001353,9606166881116),(9605682001353,9606166881116)⟩,⟨(14966037293936,14973619970111),(14966037293936,14973619970111)⟩,⟨(14966037293936,14973619970111),(14966037293936,14973619970111)⟩,⟨(11445274222012,11450495069170),(11445274222012,11450495069170)⟩,⟨(101512674624331,101567680019961),(101580427452729,101635485411005)⟩⟩
private theorem minor310Cell21Weight40Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (24475073/250000000 : ℝ)≤minorWeight p (49373/50000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (49373/50000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((24475073/250000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight40Corner3.range
    (RatInterval.point (49373/50000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight40 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(33573/50000:ℚ), (49373/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (24475073/250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight40Corner0Sound p hp) (minor310Cell21Weight40Corner1Sound p hp) (minor310Cell21Weight40Corner2Sound p hp) (minor310Cell21Weight40Corner3Sound p hp)


private def minor310Cell21Weight41Corner0 : MinorBoxPowers := ⟨⟨(6298068075568,6301722664228),(6298068075568,6301722664228)⟩,⟨(6298068075568,6301722664228),(6298068075568,6301722664228)⟩,⟨(9605682001353,9606166881116),(9605682001353,9606166881116)⟩,⟨(7085169939021,7093394967389),(7085169939021,7093394967389)⟩,⟨(38369550492601,38381612033344),(38392262393487,38404336385631)⟩⟩
private theorem minor310Cell21Weight41Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (165994939/1250000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (49373/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (49373/50000:ℚ))
  have h0 : (((165994939/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (49373/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight41Corner1 : MinorBoxPowers := ⟨⟨(6298068075568,6301722664228),(6298068075568,6301722664228)⟩,⟨(14966037293936,14973619970111),(14966037293936,14973619970111)⟩,⟨(9605682001353,9606166881116),(9605682001353,9606166881116)⟩,⟨(9783859764215,9784579613568),(9783859764215,9784579613568)⟩,⟨(66883543539591,66913259007957),(66926367685725,66956112197569)⟩⟩
private theorem minor310Cell21Weight41Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (165994939/1250000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (49373/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (49373/50000:ℚ))
  have h0 : (((165994939/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (49373/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight41Corner2 : MinorBoxPowers := ⟨⟨(14966037293936,14973619970111),(14966037293936,14973619970111)⟩,⟨(6298068075568,6301722664228),(6298068075568,6301722664228)⟩,⟨(9605682001353,9606166881116),(9605682001353,9606166881116)⟩,⟨(9783859764215,9784579613568),(9783859764215,9784579613568)⟩,⟨(66883543539591,66913259007957),(66926367685725,66956112197569)⟩⟩
private theorem minor310Cell21Weight41Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (165994939/1250000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (49373/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (49373/50000:ℚ))
  have h0 : (((165994939/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (49373/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight41Corner3 : MinorBoxPowers := ⟨⟨(14966037293936,14973619970111),(14966037293936,14973619970111)⟩,⟨(14966037293936,14973619970111),(14966037293936,14973619970111)⟩,⟨(9605682001353,9606166881116),(9605682001353,9606166881116)⟩,⟨(13496780970801,13510460964197),(13496780970801,13510460964197)⟩,⟨(101512674624331,101567680019961),(101580427452729,101635485411005)⟩⟩
private theorem minor310Cell21Weight41Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (165994939/1250000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (49373/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (49373/50000:ℚ))
  have h0 : (((165994939/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (49373/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight41 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(33573/50000:ℚ), (49373/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (165994939/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(33573/50000:ℚ), (49373/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight41Corner0Sound p hp) (minor310Cell21Weight41Corner1Sound p hp) (minor310Cell21Weight41Corner2Sound p hp) (minor310Cell21Weight41Corner3Sound p hp)


private theorem minor310Cell21Weight42First (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (23177/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (23177/50000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (23177/50000 : ℝ)
  have h2 : (⟨(23177/50000:ℚ), (23177/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (23177/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (864612872541/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (23177/50000:ℚ) (861957883278,864612872541)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(11454306184209/2000000000000:ℚ), (28698617841209/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (57271530921045,57397235682418)) (right:=powerIntervalFromScaled (173/100:ℚ) (57271530921045,57397235682418)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(11454306184209/2000000000000:ℚ), (58261848554959/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(67809492610517/10000000000000:ℚ), (17303769020823/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(430978941639/5000000000000:ℚ), (864612872541/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23177/50000:ℚ) (861957883278,864612872541)) (right:=powerIntervalFromScaled (23177/50000:ℚ) (861957883278,864612872541)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(721286356727/2000000000000:ℚ), (1810499355101/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(12837698780063/2000000000000:ℚ), (65608644299657/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (12837698780063/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell21Weight42Second (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((23177/50000 : ℝ)^p+(173/100 : ℝ)^p) (23177/50000 : ℝ) := by
  let v0 : ℝ := (23177/50000 : ℝ)
  have h0 : (⟨(23177/50000:ℚ), (23177/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (23177/50000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(430978941639/5000000000000:ℚ), (864612872541/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23177/50000:ℚ) (861957883278,864612872541)) (right:=powerIntervalFromScaled (23177/50000:ℚ) (861957883278,864612872541)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(11454306184209/2000000000000:ℚ), (28698617841209/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (57271530921045,57397235682418)) (right:=powerIntervalFromScaled (173/100:ℚ) (57271530921045,57397235682418)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(58133488804323/10000000000000:ℚ), (58261848554959/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(34415025372159/5000000000000:ℚ), (17303769020823/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(721286356727/2000000000000:ℚ), (1810499355101/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(16302263008529/2500000000000:ℚ), (65608644299657/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (16302263008529/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell21Weight42Data : MinorBoxPowers := ⟨⟨(861957883278,864612872541),(861957883278,864612872541)⟩,⟨(861957883278,864612872541),(861957883278,864612872541)⟩,⟨(57271530921045,57397235682418),(57271530921045,57397235682418)⟩,⟨(1609248919633,1619177754410),(1609248919633,1619177754410)⟩,⟨(199317647224025,199457102218104),(200064469803349,200204622330662)⟩⟩

private theorem minor310Cell21Weight42 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (23177/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (23177/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(40618023/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (23177/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (23177/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell21Weight42First p hp y hy)
  have boundY : minorWeight p (23177/50000 : ℝ) y (173/100 : ℝ)≤minorWeight p (23177/50000 : ℝ) (23177/50000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (23177/50000 : ℝ) y,minorWeight_swap p (23177/50000 : ℝ) (23177/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(23177/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell21Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell21Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (23177/50000:ℚ)) (RatInterval.point_contains (23177/50000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell21Weight42Data.range (RatInterval.point (23177/50000:ℚ)) (RatInterval.point (23177/50000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((40618023/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell21Weight43First (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (23177/50000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (23177/50000 : ℝ)
  have h2 : (⟨(23177/50000:ℚ), (23177/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (23177/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(11454306184209/2000000000000:ℚ), (5458463669373/400000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (57271530921045,57397235682418)) (right:=powerIntervalFromScaled (227/100:ℚ) (136014850750413,136461591734325)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(11454306184209/2000000000000:ℚ), (136461591734327/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(67809492610517/10000000000000:ℚ), (162116370980381/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(430978941639/5000000000000:ℚ), (864612872541/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23177/50000:ℚ) (861957883278,864612872541)) (right:=powerIntervalFromScaled (23177/50000:ℚ) (861957883278,864612872541)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(721286356727/2000000000000:ℚ), (1810499355101/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(12837698780063/2000000000000:ℚ), (79254969598373/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (12837698780063/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell21Weight43Second (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((23177/50000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (23177/50000 : ℝ)
  have h0 : (⟨(23177/50000:ℚ), (23177/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (23177/50000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(430978941639/5000000000000:ℚ), (864612872541/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23177/50000:ℚ) (861957883278,864612872541)) (right:=powerIntervalFromScaled (23177/50000:ℚ) (861957883278,864612872541)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(430978941639/5000000000000:ℚ), (864612872543/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1020558133801/10000000000000:ℚ), (513580046291/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(11454306184209/2000000000000:ℚ), (28698617841209/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (57271530921045,57397235682418)) (right:=powerIntervalFromScaled (173/100:ℚ) (57271530921045,57397235682418)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(59906021343413/2500000000000:ℚ), (240379623037967/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-119679532452083/5000000000000:ℚ), (-23859692528107/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-23859692528107/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell21Weight43Data : MinorBoxPowers := ⟨⟨(861957883278,864612872541),(861957883278,864612872541)⟩,⟨(57271530921045,57397235682418),(57271530921045,57397235682418)⟩,⟨(0,2),(0,2)⟩,⟨(7693259532587,7700055409443),(7693259532587,7700055409443)⟩,⟨(194432611918785,194567520543336),(195156947325244,195292528273104)⟩⟩

private theorem minor310Cell21Weight43 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (23177/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (23177/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(7920539/200000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (23177/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell21Weight43First p hp y hy)
  have boundY : minorWeight p (23177/50000 : ℝ) y (0 : ℝ)≤minorWeight p (23177/50000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (23177/50000 : ℝ) y,minorWeight_swap p (23177/50000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(23177/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell21Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell21Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (23177/50000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell21Weight43Data.range (RatInterval.point (23177/50000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((7920539/200000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell21Weight44Corner0 : MinorBoxPowers := ⟨⟨(3871282760564,3875895097175),(3871282760564,3875895097175)⟩,⟨(3871282760564,3875895097175),(3871282760564,3875895097175)⟩,⟨(44530302928963,44613936373917),(44530302928963,44613936373917)⟩,⟨(4929812167414,4941566151714),(4929812167414,4941566151714)⟩,⟨(162541163629012,162647133098700),(163028255431953,163134656560036)⟩⟩
private theorem minor310Cell21Weight44Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (284543373/10000000000 : ℝ)≤minorWeight p (37127/50000 : ℝ) (37127/50000 : ℝ) (79927/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37127/50000:ℚ))
    (RatInterval.point_contains (37127/50000:ℚ)) (RatInterval.point_contains (79927/50000:ℚ))
  have h0 : (((284543373/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight44Corner0.range
    (RatInterval.point (37127/50000:ℚ)) (RatInterval.point (37127/50000:ℚ))
    (RatInterval.point (79927/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight44Corner1 : MinorBoxPowers := ⟨⟨(3871282760564,3875895097175),(3871282760564,3875895097175)⟩,⟨(44530302928963,44613936373917),(44530302928963,44613936373917)⟩,⟨(44530302928963,44613936373917),(44530302928963,44613936373917)⟩,⟨(12250136847448,12258539017993),(12250136847448,12258539017993)⟩,⟨(428802865333120,429179727059656),(430140788257552,430519139329703)⟩⟩
private theorem minor310Cell21Weight44Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (284543373/10000000000 : ℝ)≤minorWeight p (37127/50000 : ℝ) (79927/50000 : ℝ) (79927/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37127/50000:ℚ))
    (RatInterval.point_contains (79927/50000:ℚ)) (RatInterval.point_contains (79927/50000:ℚ))
  have h0 : (((284543373/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight44Corner1.range
    (RatInterval.point (37127/50000:ℚ)) (RatInterval.point (79927/50000:ℚ))
    (RatInterval.point (79927/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight44Corner2 : MinorBoxPowers := ⟨⟨(44530302928963,44613936373917),(44530302928963,44613936373917)⟩,⟨(3871282760564,3875895097175),(3871282760564,3875895097175)⟩,⟨(44530302928963,44613936373917),(44530302928963,44613936373917)⟩,⟨(12250136847448,12258539017993),(12250136847448,12258539017993)⟩,⟨(428802865333120,429179727059656),(430140788257552,430519139329703)⟩⟩
private theorem minor310Cell21Weight44Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (284543373/10000000000 : ℝ)≤minorWeight p (79927/50000 : ℝ) (37127/50000 : ℝ) (79927/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (79927/50000:ℚ))
    (RatInterval.point_contains (37127/50000:ℚ)) (RatInterval.point_contains (79927/50000:ℚ))
  have h0 : (((284543373/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight44Corner2.range
    (RatInterval.point (79927/50000:ℚ)) (RatInterval.point (37127/50000:ℚ))
    (RatInterval.point (79927/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight44Corner3 : MinorBoxPowers := ⟨⟨(44530302928963,44613936373917),(44530302928963,44613936373917)⟩,⟨(44530302928963,44613936373917),(44530302928963,44613936373917)⟩,⟨(44530302928963,44613936373917),(44530302928963,44613936373917)⟩,⟨(30368075256711,30482252417016),(30368075256711,30482252417016)⟩,⟨(790643418651757,791451470330851),(793148512741538,793959711733186)⟩⟩
private theorem minor310Cell21Weight44Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (284543373/10000000000 : ℝ)≤minorWeight p (79927/50000 : ℝ) (79927/50000 : ℝ) (79927/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (79927/50000:ℚ))
    (RatInterval.point_contains (79927/50000:ℚ)) (RatInterval.point_contains (79927/50000:ℚ))
  have h0 : (((284543373/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight44Corner3.range
    (RatInterval.point (79927/50000:ℚ)) (RatInterval.point (79927/50000:ℚ))
    (RatInterval.point (79927/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight44 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37127/50000:ℚ), (79927/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37127/50000:ℚ), (79927/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37127/50000:ℚ), (79927/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (284543373/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37127/50000:ℚ), (79927/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight44Corner0Sound p hp) (minor310Cell21Weight44Corner1Sound p hp) (minor310Cell21Weight44Corner2Sound p hp) (minor310Cell21Weight44Corner3Sound p hp)


private def minor310Cell21Weight45Corner0 : MinorBoxPowers := ⟨⟨(2592628829732,2597023796184),(2592628829732,2597023796184)⟩,⟨(5956450474872,5960323877561),(5956450474872,5960323877561)⟩,⟨(15604933550832,15613659893124),(15604933550832,15613659893124)⟩,⟨(4985187893168,4996885970899),(4985187893168,4996885970899)⟩,⟨(44227562430592,44242934750334),(44280038552570,44295441388811)⟩⟩
private theorem minor310Cell21Weight45Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (228627697/2500000000 : ℝ)≤minorWeight p (98219/150000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (98219/150000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((228627697/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight45Corner0.range
    (RatInterval.point (98219/150000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight45Corner1 : MinorBoxPowers := ⟨⟨(2592628829732,2597023796184),(2592628829732,2597023796184)⟩,⟨(15604933550832,15613659893124),(15604933550832,15613659893124)⟩,⟨(15604933550832,15613659893124),(15604933550832,15613659893124)⟩,⟨(7139057538266,7147162786567),(7139057538266,7147162786567)⟩,⟨(77941796615302,77979213924781),(78026746363173,78064224330584)⟩⟩
private theorem minor310Cell21Weight45Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (228627697/2500000000 : ℝ)≤minorWeight p (98219/150000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (98219/150000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((228627697/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight45Corner1.range
    (RatInterval.point (98219/150000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight45Corner2 : MinorBoxPowers := ⟨⟨(10131986130379,10132153032938),(10131986130379,10132153032938)⟩,⟨(5956450474872,5960323877561),(5956450474872,5960323877561)⟩,⟨(15604933550832,15613659893124),(15604933550832,15613659893124)⟩,⟨(8284654905160,8289905750803),(8284654905160,8289905750803)⟩,⟨(69919371697830,69951161724227),(69966862051394,69998684779199)⟩⟩
private theorem minor310Cell21Weight45Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (228627697/2500000000 : ℝ)≤minorWeight p (150619/150000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (150619/150000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((228627697/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight45Corner2.range
    (RatInterval.point (150619/150000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight45Corner3 : MinorBoxPowers := ⟨⟨(10131986130379,10132153032938),(10131986130379,10132153032938)⟩,⟨(15604933550832,15613659893124),(15604933550832,15613659893124)⟩,⟨(15604933550832,15613659893124),(15604933550832,15613659893124)⟩,⟨(11857245939038,11864071990884),(11857245939038,11864071990884)⟩,⟨(109443525916306,109504754100750),(109522175926685,109583466512264)⟩⟩
private theorem minor310Cell21Weight45Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (228627697/2500000000 : ℝ)≤minorWeight p (150619/150000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (150619/150000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((228627697/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight45Corner3.range
    (RatInterval.point (150619/150000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight45 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(98219/150000:ℚ), (150619/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (228627697/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight45Corner0Sound p hp) (minor310Cell21Weight45Corner1Sound p hp) (minor310Cell21Weight45Corner2Sound p hp) (minor310Cell21Weight45Corner3Sound p hp)


private def minor310Cell21Weight46Corner0 : MinorBoxPowers := ⟨⟨(5956450474872,5960323877561),(5956450474872,5960323877561)⟩,⟨(5956450474872,5960323877561),(5956450474872,5960323877561)⟩,⟨(10131986130379,10132153032938),(10131986130379,10132153032938)⟩,⟨(6796719820810,6805562332905),(6796719820810,6805562332905)⟩,⟨(37913417297312,37925229439177),(37936365991724,37948190650660)⟩⟩
private theorem minor310Cell21Weight46Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1270537393/10000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (150619/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (150619/150000:ℚ))
  have h0 : (((1270537393/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (150619/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight46Corner1 : MinorBoxPowers := ⟨⟨(5956450474872,5960323877561),(5956450474872,5960323877561)⟩,⟨(15604933550832,15613659893124),(15604933550832,15613659893124)⟩,⟨(10131986130379,10132153032938),(10131986130379,10132153032938)⟩,⟨(9733268817958,9734154857781),(9733268817958,9734154857781)⟩,⟨(69919371697830,69951161724227),(69966862051394,69998684779199)⟩⟩
private theorem minor310Cell21Weight46Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1270537393/10000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (150619/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (150619/150000:ℚ))
  have h0 : (((1270537393/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (150619/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight46Corner2 : MinorBoxPowers := ⟨⟨(15604933550832,15613659893124),(15604933550832,15613659893124)⟩,⟨(5956450474872,5960323877561),(5956450474872,5960323877561)⟩,⟨(10131986130379,10132153032938),(10131986130379,10132153032938)⟩,⟨(9733268817958,9734154857781),(9733268817958,9734154857781)⟩,⟨(69919371697830,69951161724227),(69966862051394,69998684779199)⟩⟩
private theorem minor310Cell21Weight46Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1270537393/10000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (150619/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (150619/150000:ℚ))
  have h0 : (((1270537393/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (150619/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight46Corner3 : MinorBoxPowers := ⟨⟨(15604933550832,15613659893124),(15604933550832,15613659893124)⟩,⟨(15604933550832,15613659893124),(15604933550832,15613659893124)⟩,⟨(10131986130379,10132153032938),(10131986130379,10132153032938)⟩,⟨(13922989190342,13938565128520),(13922989190342,13938565128520)⟩,⟨(109443525916306,109504754100750),(109522175926685,109583466512264)⟩⟩
private theorem minor310Cell21Weight46Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1270537393/10000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (150619/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (150619/150000:ℚ))
  have h0 : (((1270537393/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (150619/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight46 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(98219/150000:ℚ), (150619/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1270537393/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(98219/150000:ℚ), (150619/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight46Corner0Sound p hp) (minor310Cell21Weight46Corner1Sound p hp) (minor310Cell21Weight46Corner2Sound p hp) (minor310Cell21Weight46Corner3Sound p hp)


private theorem minor310Cell21Weight47First (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (74281/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (74281/150000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (74281/150000 : ℝ)
  have h2 : (⟨(74281/150000:ℚ), (74281/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (74281/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (133385976919/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (74281/150000:ℚ) (1064092315372,1067087815352)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(54168818820111/10000000000000:ℚ), (27141957472893/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (54168818820111,54283914945786)) (right:=powerIntervalFromScaled (17/10:ℚ) (54168818820111,54283914945786)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(54168818820111/10000000000000:ℚ), (27675501380569/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(64135881483011/10000000000000:ℚ), (8219623910029/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(266023078843/2500000000000:ℚ), (133385976919/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (74281/150000:ℚ) (1064092315372,1067087815352)) (right:=powerIntervalFromScaled (74281/150000:ℚ) (1064092315372,1067087815352)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1113040561879/2500000000000:ℚ), (893792754139/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14916729428079/2500000000000:ℚ), (15326207258179/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14916729428079/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell21Weight47Second (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((74281/150000 : ℝ)^p+(17/10 : ℝ)^p) (74281/150000 : ℝ) := by
  let v0 : ℝ := (74281/150000 : ℝ)
  have h0 : (⟨(74281/150000:ℚ), (74281/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (74281/150000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(266023078843/2500000000000:ℚ), (133385976919/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (74281/150000:ℚ) (1064092315372,1067087815352)) (right:=powerIntervalFromScaled (74281/150000:ℚ) (1064092315372,1067087815352)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(54168818820111/10000000000000:ℚ), (27141957472893/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (54168818820111,54283914945786)) (right:=powerIntervalFromScaled (17/10:ℚ) (54168818820111,54283914945786)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(55232911135483/10000000000000:ℚ), (27675501380569/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(65395766784411/10000000000000:ℚ), (8219623910029/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1113040561879/2500000000000:ℚ), (893792754139/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(15231700753429/2500000000000:ℚ), (15326207258179/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (15231700753429/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell21Weight47Data : MinorBoxPowers := ⟨⟨(1064092315372,1067087815352),(1064092315372,1067087815352)⟩,⟨(1064092315372,1067087815352),(1064092315372,1067087815352)⟩,⟨(54168818820111,54283914945786),(54168818820111,54283914945786)⟩,⟨(1882836821194,1893452396818),(1882836821194,1893452396818)⟩,⟨(184189717811560,184315187768020),(184858119745171,184984201637429)⟩⟩

private theorem minor310Cell21Weight47 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (74281/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (74281/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(102799029/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (74281/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (74281/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell21Weight47First p hp y hy)
  have boundY : minorWeight p (74281/150000 : ℝ) y (17/10 : ℝ)≤minorWeight p (74281/150000 : ℝ) (74281/150000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (74281/150000 : ℝ) y,minorWeight_swap p (74281/150000 : ℝ) (74281/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(74281/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell21Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell21Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (74281/150000:ℚ)) (RatInterval.point_contains (74281/150000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell21Weight47Data.range (RatInterval.point (74281/150000:ℚ)) (RatInterval.point (74281/150000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((102799029/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell21Weight48First (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (74281/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (74281/150000 : ℝ)
  have h2 : (⟨(74281/150000:ℚ), (74281/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (74281/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(54168818820111/10000000000000:ℚ), (142294574462759/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (54168818820111,54283914945786)) (right:=powerIntervalFromScaled (23/10:ℚ) (141821289510390,142294574462759)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(54168818820111/10000000000000:ℚ), (142294574462761/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(64135881483011/10000000000000:ℚ), (169045954461761/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(266023078843/2500000000000:ℚ), (133385976919/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (74281/150000:ℚ) (1064092315372,1067087815352)) (right:=powerIntervalFromScaled (74281/150000:ℚ) (1064092315372,1067087815352)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1113040561879/2500000000000:ℚ), (893792754139/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14916729428079/2500000000000:ℚ), (32918758442849/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14916729428079/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell21Weight48Second (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((74281/150000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (74281/150000 : ℝ)
  have h0 : (⟨(74281/150000:ℚ), (74281/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (74281/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(266023078843/2500000000000:ℚ), (133385976919/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (74281/150000:ℚ) (1064092315372,1067087815352)) (right:=powerIntervalFromScaled (74281/150000:ℚ) (1064092315372,1067087815352)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(266023078843/2500000000000:ℚ), (533543907677/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(6299426507/50000000000:ℚ), (1267700324641/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(54168818820111/10000000000000:ℚ), (27141957472893/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (54168818820111,54283914945786)) (right:=powerIntervalFromScaled (17/10:ℚ) (54168818820111,54283914945786)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(14165146121459/625000000000:ℚ), (28417629474119/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-7065035952861/312500000000:ℚ), (-225374637618703/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-225374637618703/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell21Weight48Data : MinorBoxPowers := ⟨⟨(1064092315372,1067087815352),(1064092315372,1067087815352)⟩,⟨(54168818820111,54283914945786),(54168818820111,54283914945786)⟩,⟨(0,2),(0,2)⟩,⟨(8150413826678,8156028194588),(8150413826678,8156028194588)⟩,⟨(178358372894837,178478528434037),(179001760054539,179122499783892)⟩⟩

private theorem minor310Cell21Weight48 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (74281/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (74281/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(457283169/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (74281/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell21Weight48First p hp y hy)
  have boundY : minorWeight p (74281/150000 : ℝ) y (0 : ℝ)≤minorWeight p (74281/150000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (74281/150000 : ℝ) y,minorWeight_swap p (74281/150000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(74281/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell21Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell21Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (74281/150000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell21Weight48Data.range (RatInterval.point (74281/150000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((457283169/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell21Weight49Corner0 : MinorBoxPowers := ⟨⟨(3147648721113,3152217227211),(3147648721113,3152217227211)⟩,⟨(3147648721113,3152217227211),(3147648721113,3152217227211)⟩,⟨(48802935631218,48900221761253),(48802935631218,48900221761253)⟩,⟨(4225243490097,4237517451143),(4225243490097,4237517451143)⟩,⟨(177625770320534,177745261323970),(178204574115523,178324590087057)⟩⟩
private theorem minor310Cell21Weight49Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (118470579/5000000000 : ℝ)≤minorWeight p (104381/150000 : ℝ) (104381/150000 : ℝ) (246781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (104381/150000:ℚ))
    (RatInterval.point_contains (104381/150000:ℚ)) (RatInterval.point_contains (246781/150000:ℚ))
  have h0 : (((118470579/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight49Corner0.range
    (RatInterval.point (104381/150000:ℚ)) (RatInterval.point (104381/150000:ℚ))
    (RatInterval.point (246781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight49Corner1 : MinorBoxPowers := ⟨⟨(3147648721113,3152217227211),(3147648721113,3152217227211)⟩,⟨(48802935631218,48900221761253),(48802935631218,48900221761253)⟩,⟨(48802935631218,48900221761253),(48802935631218,48900221761253)⟩,⟨(11737099203615,11743452025421),(11737099203615,11743452025421)⟩,⟨(491389828999844,491837358591747),(493028379359677,493477785227724)⟩⟩
private theorem minor310Cell21Weight49Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (118470579/5000000000 : ℝ)≤minorWeight p (104381/150000 : ℝ) (246781/150000 : ℝ) (246781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (104381/150000:ℚ))
    (RatInterval.point_contains (246781/150000:ℚ)) (RatInterval.point_contains (246781/150000:ℚ))
  have h0 : (((118470579/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight49Corner1.range
    (RatInterval.point (104381/150000:ℚ)) (RatInterval.point (246781/150000:ℚ))
    (RatInterval.point (246781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight49Corner2 : MinorBoxPowers := ⟨⟨(48802935631218,48900221761253),(48802935631218,48900221761253)⟩,⟨(3147648721113,3152217227211),(3147648721113,3152217227211)⟩,⟨(48802935631218,48900221761253),(48802935631218,48900221761253)⟩,⟨(11737099203615,11743452025421),(11737099203615,11743452025421)⟩,⟨(491389828999844,491837358591747),(493028379359677,493477785227724)⟩⟩
private theorem minor310Cell21Weight49Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (118470579/5000000000 : ℝ)≤minorWeight p (246781/150000 : ℝ) (104381/150000 : ℝ) (246781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (246781/150000:ℚ))
    (RatInterval.point_contains (104381/150000:ℚ)) (RatInterval.point_contains (246781/150000:ℚ))
  have h0 : (((118470579/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight49Corner2.range
    (RatInterval.point (246781/150000:ℚ)) (RatInterval.point (104381/150000:ℚ))
    (RatInterval.point (246781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight49Corner3 : MinorBoxPowers := ⟨⟨(48802935631218,48900221761253),(48802935631218,48900221761253)⟩,⟨(48802935631218,48900221761253),(48802935631218,48900221761253)⟩,⟨(48802935631218,48900221761253),(48802935631218,48900221761253)⟩,⟨(32509482097455,32639223229740),(32509482097455,32639223229740)⟩,⟨(922708034081110,923684406726918),(925811203505290,926791587116326)⟩⟩
private theorem minor310Cell21Weight49Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (118470579/5000000000 : ℝ)≤minorWeight p (246781/150000 : ℝ) (246781/150000 : ℝ) (246781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (246781/150000:ℚ))
    (RatInterval.point_contains (246781/150000:ℚ)) (RatInterval.point_contains (246781/150000:ℚ))
  have h0 : (((118470579/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight49Corner3.range
    (RatInterval.point (246781/150000:ℚ)) (RatInterval.point (246781/150000:ℚ))
    (RatInterval.point (246781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight49 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(104381/150000:ℚ), (246781/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(104381/150000:ℚ), (246781/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(104381/150000:ℚ), (246781/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (118470579/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(104381/150000:ℚ), (246781/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight49Corner0Sound p hp) (minor310Cell21Weight49Corner1Sound p hp) (minor310Cell21Weight49Corner2Sound p hp) (minor310Cell21Weight49Corner3Sound p hp)


private def minor310Cell21Weight50Corner0 : MinorBoxPowers := ⟨⟨(2388048688970,2392343568888),(2388048688970,2392343568888)⟩,⟨(5627771863351,5631832606970),(5627771863351,5631832606970)⟩,⟨(16262291682280,16272229096732),(16262291682280,16272229096732)⟩,⟨(4733614892623,4745549951722),(4733614892623,4745549951722)⟩,⟨(44611337671991,44626933504057),(44668022628915,44683651540146)⟩⟩
private theorem minor310Cell21Weight50Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (426425671/5000000000 : ℝ)≤minorWeight p (95719/150000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (95719/150000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((426425671/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight50Corner0.range
    (RatInterval.point (95719/150000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight50Corner1 : MinorBoxPowers := ⟨⟨(2388048688970,2392343568888),(2388048688970,2392343568888)⟩,⟨(16262291682280,16272229096732),(16262291682280,16272229096732)⟩,⟨(16262291682280,16272229096732),(16262291682280,16272229096732)⟩,⟨(7031121278730,7039465062041),(7031121278730,7039465062041)⟩,⟨(82305801658205,82346362564770),(82401888035552,82442518777404)⟩⟩
private theorem minor310Cell21Weight50Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (426425671/5000000000 : ℝ)≤minorWeight p (95719/150000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (95719/150000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((426425671/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight50Corner1.range
    (RatInterval.point (95719/150000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight50Corner2 : MinorBoxPowers := ⟨⟨(10677216157952,10678095146957),(10677216157952,10678095146957)⟩,⟨(5627771863351,5631832606970),(5627771863351,5631832606970)⟩,⟨(16262291682280,16272229096732),(16262291682280,16272229096732)⟩,⟨(8271450385224,8276737314282),(8271450385224,8276737314282)⟩,⟨(73200408913083,73234475701177),(73256793338642,73290899557913)⟩⟩
private theorem minor310Cell21Weight50Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (426425671/5000000000 : ℝ)≤minorWeight p (153119/150000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (153119/150000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((426425671/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight50Corner2.range
    (RatInterval.point (153119/150000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight50Corner3 : MinorBoxPowers := ⟨⟨(10677216157952,10678095146957),(10677216157952,10678095146957)⟩,⟨(16262291682280,16272229096732),(16262291682280,16272229096732)⟩,⟨(16262291682280,16272229096732),(16262291682280,16272229096732)⟩,⟨(12277566087029,12286079904843),(12277566087029,12286079904843)⟩,⟨(117872199868365,117940188723534),(117967681217222,118035747485700)⟩⟩
private theorem minor310Cell21Weight50Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (426425671/5000000000 : ℝ)≤minorWeight p (153119/150000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (153119/150000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((426425671/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight50Corner3.range
    (RatInterval.point (153119/150000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight50 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(95719/150000:ℚ), (153119/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (426425671/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight50Corner0Sound p hp) (minor310Cell21Weight50Corner1Sound p hp) (minor310Cell21Weight50Corner2Sound p hp) (minor310Cell21Weight50Corner3Sound p hp)


private def minor310Cell21Weight51Corner0 : MinorBoxPowers := ⟨⟨(5627771863351,5631832606970),(5627771863351,5631832606970)⟩,⟨(5627771863351,5631832606970),(5627771863351,5631832606970)⟩,⟨(10677216157952,10678095146957),(10677216157952,10678095146957)⟩,⟨(6515189705236,6524595225063),(6515189705236,6524595225063)⟩,⟨(37588870895111,37600506366045),(37614880397934,37626530003389)⟩⟩
private theorem minor310Cell21Weight51Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1216315487/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (153119/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (153119/150000:ℚ))
  have h0 : (((1216315487/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (153119/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight51Corner1 : MinorBoxPowers := ⟨⟨(5627771863351,5631832606970),(5627771863351,5631832606970)⟩,⟨(16262291682280,16272229096732),(16262291682280,16272229096732)⟩,⟨(10677216157952,10678095146957),(10677216157952,10678095146957)⟩,⟨(9677400889294,9678469428843),(9677400889294,9678469428843)⟩,⟨(73200408913083,73234475701177),(73256793338642,73290899557913)⟩⟩
private theorem minor310Cell21Weight51Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1216315487/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (153119/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (153119/150000:ℚ))
  have h0 : (((1216315487/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (153119/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight51Corner2 : MinorBoxPowers := ⟨⟨(16262291682280,16272229096732),(16262291682280,16272229096732)⟩,⟨(5627771863351,5631832606970),(5627771863351,5631832606970)⟩,⟨(10677216157952,10678095146957),(10677216157952,10678095146957)⟩,⟨(9677400889294,9678469428843),(9677400889294,9678469428843)⟩,⟨(73200408913083,73234475701177),(73256793338642,73290899557913)⟩⟩
private theorem minor310Cell21Weight51Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1216315487/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (153119/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (153119/150000:ℚ))
  have h0 : (((1216315487/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (153119/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight51Corner3 : MinorBoxPowers := ⟨⟨(16262291682280,16272229096732),(16262291682280,16272229096732)⟩,⟨(16262291682280,16272229096732),(16262291682280,16272229096732)⟩,⟨(10677216157952,10678095146957),(10677216157952,10678095146957)⟩,⟨(14356870771878,14374422266915),(14356870771878,14374422266915)⟩,⟨(117872199868365,117940188723534),(117967681217222,118035747485700)⟩⟩
private theorem minor310Cell21Weight51Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1216315487/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (153119/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (153119/150000:ℚ))
  have h0 : (((1216315487/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (153119/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight51 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(95719/150000:ℚ), (153119/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1216315487/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(95719/150000:ℚ), (153119/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight51Corner0Sound p hp) (minor310Cell21Weight51Corner1Sound p hp) (minor310Cell21Weight51Corner2Sound p hp) (minor310Cell21Weight51Corner3Sound p hp)


private theorem minor310Cell21Weight52First (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (79031/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (79031/150000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (79031/150000 : ℝ)
  have h2 : (⟨(79031/150000:ℚ), (79031/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (79031/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (649953973197/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (79031/150000:ℚ) (1296580314234,1299907946394)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(51183413247171/10000000000000:ℚ), (25644256630119/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (51183413247171,51288513260238)) (right:=powerIntervalFromScaled (167/100:ℚ) (51183413247171,51288513260238)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(51183413247171/10000000000000:ℚ), (6573552650829/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(1212023225693/200000000000:ℚ), (62475044393479/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(648290157117/5000000000000:ℚ), (649953973197/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (79031/150000:ℚ) (1296580314234,1299907946394)) (right:=powerIntervalFromScaled (79031/150000:ℚ) (1296580314234,1299907946394)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1084978406951/2000000000000:ℚ), (5444014479499/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(55157146805151/10000000000000:ℚ), (14262538089681/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (55157146805151/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell21Weight52Second (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((79031/150000 : ℝ)^p+(167/100 : ℝ)^p) (79031/150000 : ℝ) := by
  let v0 : ℝ := (79031/150000 : ℝ)
  have h0 : (⟨(79031/150000:ℚ), (79031/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (79031/150000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(648290157117/5000000000000:ℚ), (649953973197/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (79031/150000:ℚ) (1296580314234,1299907946394)) (right:=powerIntervalFromScaled (79031/150000:ℚ) (1296580314234,1299907946394)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(51183413247171/10000000000000:ℚ), (25644256630119/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (51183413247171,51288513260238)) (right:=powerIntervalFromScaled (167/100:ℚ) (51183413247171,51288513260238)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10495998712281/2000000000000:ℚ), (6573552650829/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(62136312376703/10000000000000:ℚ), (62475044393479/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1084978406951/2000000000000:ℚ), (5444014479499/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(14173074474301/2500000000000:ℚ), (14262538089681/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (14173074474301/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell21Weight52Data : MinorBoxPowers := ⟨⟨(1296580314234,1299907946394),(1296580314234,1299907946394)⟩,⟨(1296580314234,1299907946394),(1296580314234,1299907946394)⟩,⟨(51183413247171,51288513260238),(51183413247171,51288513260238)⟩,⟨(2181594220253,2192806574317),(2181594220253,2192806574317)⟩,⟨(170501662574783,170614728689591),(171099457651840,171213060252140)⟩⟩

private theorem minor310Cell21Weight52 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (79031/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (79031/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(128609103/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (79031/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (79031/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell21Weight52First p hp y hy)
  have boundY : minorWeight p (79031/150000 : ℝ) y (167/100 : ℝ)≤minorWeight p (79031/150000 : ℝ) (79031/150000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (79031/150000 : ℝ) y,minorWeight_swap p (79031/150000 : ℝ) (79031/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(79031/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell21Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell21Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (79031/150000:ℚ)) (RatInterval.point_contains (79031/150000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell21Weight52Data.range (RatInterval.point (79031/150000:ℚ)) (RatInterval.point (79031/150000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((128609103/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell21Weight53First (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (79031/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (79031/150000 : ℝ)
  have h2 : (⟨(79031/150000:ℚ), (79031/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (79031/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(51183413247171/10000000000000:ℚ), (37074105794691/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (51183413247171,51288513260238)) (right:=powerIntervalFromScaled (233/100:ℚ) (147795514108550,148296423178764)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(51183413247171/10000000000000:ℚ), (74148211589383/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(1212023225693/200000000000:ℚ), (1409409205891/80000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(648290157117/5000000000000:ℚ), (649953973197/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (79031/150000:ℚ) (1296580314234,1299907946394)) (right:=powerIntervalFromScaled (79031/150000:ℚ) (1296580314234,1299907946394)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1084978406951/2000000000000:ℚ), (5444014479499/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(55157146805151/10000000000000:ℚ), (8537562935081/500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (55157146805151/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell21Weight53Second (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((79031/150000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (79031/150000 : ℝ)
  have h0 : (⟨(79031/150000:ℚ), (79031/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (79031/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(648290157117/5000000000000:ℚ), (649953973197/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (79031/150000:ℚ) (1296580314234,1299907946394)) (right:=powerIntervalFromScaled (79031/150000:ℚ) (1296580314234,1299907946394)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(648290157117/5000000000000:ℚ), (324976986599/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1535151092053/10000000000000:ℚ), (1544290640319/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(51183413247171/10000000000000:ℚ), (25644256630119/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (51183413247171,51288513260238)) (right:=powerIntervalFromScaled (167/100:ℚ) (51183413247171,51288513260238)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(214151401026163/10000000000000:ℚ), (214796293533877/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-6664410701307/312500000000:ℚ), (-53151777596461/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-53151777596461/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell21Weight53Data : MinorBoxPowers := ⟨⟨(1296580314234,1299907946394),(1296580314234,1299907946394)⟩,⟨(51183413247171,51288513260238),(51183413247171,51288513260238)⟩,⟨(0,2),(0,2)⟩,⟨(8589624026620,8594022060014),(8589624026620,8594022060014)⟩,⟨(163628462101927,163735395598388),(164198826109125,164306265981575)⟩⟩

private theorem minor310Cell21Weight53 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (79031/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (79031/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(525215599/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (79031/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell21Weight53First p hp y hy)
  have boundY : minorWeight p (79031/150000 : ℝ) y (0 : ℝ)≤minorWeight p (79031/150000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (79031/150000 : ℝ) y,minorWeight_swap p (79031/150000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(79031/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell21Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell21Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (79031/150000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell21Weight53Data.range (RatInterval.point (79031/150000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((525215599/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell21Weight54Corner0 : MinorBoxPowers := ⟨⟨(2522765663344,2527128813249),(2522765663344,2527128813249)⟩,⟨(2522765663344,2527128813249),(2522765663344,2527128813249)⟩,⟨(53348623642148,53460952325770),(53348623642148,53460952325770)⟩,⟨(3582794830490,3595198510494),(3582794830490,3595198510494)⟩,⟨(195904700274926,196040975941874),(196589882677597,196726795517183)⟩⟩
private theorem minor310Cell21Weight54Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (91060163/5000000000 : ℝ)≤minorWeight p (97381/150000 : ℝ) (97381/150000 : ℝ) (253781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97381/150000:ℚ))
    (RatInterval.point_contains (97381/150000:ℚ)) (RatInterval.point_contains (253781/150000:ℚ))
  have h0 : (((91060163/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight54Corner0.range
    (RatInterval.point (97381/150000:ℚ)) (RatInterval.point (97381/150000:ℚ))
    (RatInterval.point (253781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight54Corner1 : MinorBoxPowers := ⟨⟨(2522765663344,2527128813249),(2522765663344,2527128813249)⟩,⟨(53348623642148,53460952325770),(53348623642148,53460952325770)⟩,⟨(53348623642148,53460952325770),(53348623642148,53460952325770)⟩,⟨(11175036914120,11179232015521),(11175036914120,11179232015521)⟩,⟨(562994954466798,563525615490889),(564986674363902,565519679522159)⟩⟩
private theorem minor310Cell21Weight54Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (91060163/5000000000 : ℝ)≤minorWeight p (97381/150000 : ℝ) (253781/150000 : ℝ) (253781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97381/150000:ℚ))
    (RatInterval.point_contains (253781/150000:ℚ)) (RatInterval.point_contains (253781/150000:ℚ))
  have h0 : (((91060163/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight54Corner1.range
    (RatInterval.point (97381/150000:ℚ)) (RatInterval.point (253781/150000:ℚ))
    (RatInterval.point (253781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight54Corner2 : MinorBoxPowers := ⟨⟨(53348623642148,53460952325770),(53348623642148,53460952325770)⟩,⟨(2522765663344,2527128813249),(2522765663344,2527128813249)⟩,⟨(53348623642148,53460952325770),(53348623642148,53460952325770)⟩,⟨(11175036914120,11179232015521),(11175036914120,11179232015521)⟩,⟨(562994954466798,563525615490889),(564986674363902,565519679522159)⟩⟩
private theorem minor310Cell21Weight54Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (91060163/5000000000 : ℝ)≤minorWeight p (253781/150000 : ℝ) (97381/150000 : ℝ) (253781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (253781/150000:ℚ))
    (RatInterval.point_contains (97381/150000:ℚ)) (RatInterval.point_contains (253781/150000:ℚ))
  have h0 : (((91060163/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight54Corner2.range
    (RatInterval.point (253781/150000:ℚ)) (RatInterval.point (97381/150000:ℚ))
    (RatInterval.point (253781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight54Corner3 : MinorBoxPowers := ⟨⟨(53348623642148,53460952325770),(53348623642148,53460952325770)⟩,⟨(53348623642148,53460952325770),(53348623642148,53460952325770)⟩,⟨(53348623642148,53460952325770),(53348623642148,53460952325770)⟩,⟨(34735620207765,34882050011132),(34735620207765,34882050011132)⟩,⟨(1072189284754019,1073361500984649),(1075998116575086,1077175389795271)⟩⟩
private theorem minor310Cell21Weight54Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (91060163/5000000000 : ℝ)≤minorWeight p (253781/150000 : ℝ) (253781/150000 : ℝ) (253781/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (253781/150000:ℚ))
    (RatInterval.point_contains (253781/150000:ℚ)) (RatInterval.point_contains (253781/150000:ℚ))
  have h0 : (((91060163/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight54Corner3.range
    (RatInterval.point (253781/150000:ℚ)) (RatInterval.point (253781/150000:ℚ))
    (RatInterval.point (253781/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight54 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97381/150000:ℚ), (253781/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97381/150000:ℚ), (253781/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97381/150000:ℚ), (253781/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (91060163/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97381/150000:ℚ), (253781/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight54Corner0Sound p hp) (minor310Cell21Weight54Corner1Sound p hp) (minor310Cell21Weight54Corner2Sound p hp) (minor310Cell21Weight54Corner3Sound p hp)


private def minor310Cell21Weight55Corner0 : MinorBoxPowers := ⟨⟨(2194831679730,2199011838224),(2194831679730,2199011838224)⟩,⟨(5311761433706,5315979603858),(5311761433706,5315979603858)⟩,⟨(16938397143288,16949615053501),(16938397143288,16949615053501)⟩,⟨(4489373258500,4501495363647),(4489373258500,4501495363647)⟩,⟨(45129529776693,45145428629973),(45190602266815,45206536925201)⟩⟩
private theorem minor310Cell21Weight55Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (158817637/2000000000 : ℝ)≤minorWeight p (31073/50000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (31073/50000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((158817637/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight55Corner0.range
    (RatInterval.point (31073/50000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight55Corner1 : MinorBoxPowers := ⟨⟨(2194831679730,2199011838224),(2194831679730,2199011838224)⟩,⟨(16938397143288,16949615053501),(16938397143288,16949615053501)⟩,⟨(16938397143288,16949615053501),(16938397143288,16949615053501)⟩,⟨(6917842710898,6926430846856),(6917842710898,6926430846856)⟩,⟨(86964540123254,87008516625616),(87072750337910,87116806881715)⟩⟩
private theorem minor310Cell21Weight55Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (158817637/2000000000 : ℝ)≤minorWeight p (31073/50000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (31073/50000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((158817637/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight55Corner1.range
    (RatInterval.point (31073/50000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight55Corner2 : MinorBoxPowers := ⟨⟨(11242239005705,11243892879510),(11242239005705,11243892879510)⟩,⟨(5311761433706,5315979603858),(5311761433706,5315979603858)⟩,⟨(16938397143288,16949615053501),(16938397143288,16949615053501)⟩,⟨(8252486712016,8257825338424),(8252486712016,8257825338424)⟩,⟨(76740111590332,76776673173930),(76806140256834,76842748746119)⟩⟩
private theorem minor310Cell21Weight55Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (158817637/2000000000 : ℝ)≤minorWeight p (51873/50000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (51873/50000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((158817637/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight55Corner2.range
    (RatInterval.point (51873/50000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight55Corner3 : MinorBoxPowers := ⟨⟨(11242239005705,11243892879510),(11242239005705,11243892879510)⟩,⟨(16938397143288,16949615053501),(16938397143288,16949615053501)⟩,⟨(16938397143288,16949615053501),(16938397143288,16949615053501)⟩,⟨(12706279032053,12716564598282),(12706279032053,12716564598282)⟩,⟨(126824910304642,126900234484300),(126939091616148,127014510327041)⟩⟩
private theorem minor310Cell21Weight55Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (158817637/2000000000 : ℝ)≤minorWeight p (51873/50000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (51873/50000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((158817637/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight55Corner3.range
    (RatInterval.point (51873/50000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight55 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(31073/50000:ℚ), (51873/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (158817637/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight55Corner0Sound p hp) (minor310Cell21Weight55Corner1Sound p hp) (minor310Cell21Weight55Corner2Sound p hp) (minor310Cell21Weight55Corner3Sound p hp)


private def minor310Cell21Weight56Corner0 : MinorBoxPowers := ⟨⟨(5311761433706,5315979603858),(5311761433706,5315979603858)⟩,⟨(5311761433706,5315979603858),(5311761433706,5315979603858)⟩,⟨(11242239005705,11243892879510),(11242239005705,11243892879510)⟩,⟨(6240533419275,6250448805788),(6240533419275,6250448805788)⟩,⟨(37395490705050,37407021218248),(37424588707569,37436134998886)⟩⟩
private theorem minor310Cell21Weight56Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1165100141/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (51873/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (51873/50000:ℚ))
  have h0 : (((1165100141/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (51873/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight56Corner1 : MinorBoxPowers := ⟨⟨(5311761433706,5315979603858),(5311761433706,5315979603858)⟩,⟨(16938397143288,16949615053501),(16938397143288,16949615053501)⟩,⟨(11242239005705,11243892879510),(11242239005705,11243892879510)⟩,⟨(9616270722179,9617537710852),(9616270722179,9617537710852)⟩,⟨(76740111590332,76776673173930),(76806140256834,76842748746119)⟩⟩
private theorem minor310Cell21Weight56Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1165100141/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (51873/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (51873/50000:ℚ))
  have h0 : (((1165100141/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (51873/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight56Corner2 : MinorBoxPowers := ⟨⟨(16938397143288,16949615053501),(16938397143288,16949615053501)⟩,⟨(5311761433706,5315979603858),(5311761433706,5315979603858)⟩,⟨(11242239005705,11243892879510),(11242239005705,11243892879510)⟩,⟨(9616270722179,9617537710852),(9616270722179,9617537710852)⟩,⟨(76740111590332,76776673173930),(76806140256834,76842748746119)⟩⟩
private theorem minor310Cell21Weight56Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1165100141/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (51873/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (51873/50000:ℚ))
  have h0 : (((1165100141/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (51873/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight56Corner3 : MinorBoxPowers := ⟨⟨(16938397143288,16949615053501),(16938397143288,16949615053501)⟩,⟨(16938397143288,16949615053501),(16938397143288,16949615053501)⟩,⟨(11242239005705,11243892879510),(11242239005705,11243892879510)⟩,⟨(14798462397452,14818070249673),(14798462397452,14818070249673)⟩,⟨(126824910304642,126900234484300),(126939091616148,127014510327041)⟩⟩
private theorem minor310Cell21Weight56Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (1165100141/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (51873/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (51873/50000:ℚ))
  have h0 : (((1165100141/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (51873/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight56 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(31073/50000:ℚ), (51873/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1165100141/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(31073/50000:ℚ), (51873/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight56Corner0Sound p hp) (minor310Cell21Weight56Corner1Sound p hp) (minor310Cell21Weight56Corner2Sound p hp) (minor310Cell21Weight56Corner3Sound p hp)


private theorem minor310Cell21Weight57First (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (27927/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (27927/50000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (27927/50000 : ℝ)
  have h2 : (⟨(27927/50000:ℚ), (27927/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27927/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1565383780797/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (27927/50000:ℚ) (1561741125710,1565383780797)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(48312867207921/10000000000000:ℚ), (48408562632393/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48312867207921,48408562632393)) (right:=powerIntervalFromScaled (41/25:ℚ) (48312867207921,48408562632393)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(48312867207921/10000000000000:ℚ), (4997394641319/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(28601217387089/5000000000000:ℚ), (5936904833887/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(156174112571/1000000000000:ℚ), (1565383780797/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27927/50000:ℚ) (1561741125710,1565383780797)) (right:=powerIntervalFromScaled (27927/50000:ℚ) (1561741125710,1565383780797)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(653432486997/1000000000000:ℚ), (3277913636989/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(253233037501/50000000000:ℚ), (528347234689/100000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (253233037501/50000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell21Weight57Second (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((27927/50000 : ℝ)^p+(41/25 : ℝ)^p) (27927/50000 : ℝ) := by
  let v0 : ℝ := (27927/50000 : ℝ)
  have h0 : (⟨(27927/50000:ℚ), (27927/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27927/50000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(156174112571/1000000000000:ℚ), (1565383780797/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27927/50000:ℚ) (1561741125710,1565383780797)) (right:=powerIntervalFromScaled (27927/50000:ℚ) (1561741125710,1565383780797)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(48312867207921/10000000000000:ℚ), (48408562632393/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48312867207921,48408562632393)) (right:=powerIntervalFromScaled (41/25:ℚ) (48312867207921,48408562632393)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(49874608333631/10000000000000:ℚ), (4997394641319/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(59051536267019/10000000000000:ℚ), (5936904833887/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(653432486997/1000000000000:ℚ), (3277913636989/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(52495708993041/10000000000000:ℚ), (528347234689/100000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (52495708993041/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell21Weight57Data : MinorBoxPowers := ⟨⟨(1561741125710,1565383780797),(1561741125710,1565383780797)⟩,⟨(1561741125710,1565383780797),(1561741125710,1565383780797)⟩,⟨(48312867207921,48408562632393),(48312867207921,48408562632393)⟩,⟨(2506114855722,2517819174900),(2506114855722,2517819174900)⟩,⟨(158179942743576,158282062659640),(158714229922934,158816819945893)⟩⟩

private theorem minor310Cell21Weight57 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (27927/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (27927/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(39793591/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (27927/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (27927/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell21Weight57First p hp y hy)
  have boundY : minorWeight p (27927/50000 : ℝ) y (41/25 : ℝ)≤minorWeight p (27927/50000 : ℝ) (27927/50000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (27927/50000 : ℝ) y,minorWeight_swap p (27927/50000 : ℝ) (27927/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(27927/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell21Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell21Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (27927/50000:ℚ)) (RatInterval.point_contains (27927/50000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell21Weight57Data.range (RatInterval.point (27927/50000:ℚ)) (RatInterval.point (27927/50000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((39793591/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell21Weight58First (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (27927/50000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (27927/50000 : ℝ)
  have h2 : (⟨(27927/50000:ℚ), (27927/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27927/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(48312867207921/10000000000000:ℚ), (154469757754081/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48312867207921,48408562632393)) (right:=powerIntervalFromScaled (59/25:ℚ) (153940118826844,154469757754081)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(48312867207921/10000000000000:ℚ), (154469757754083/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(28601217387089/5000000000000:ℚ), (183510072211851/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(156174112571/1000000000000:ℚ), (1565383780797/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27927/50000:ℚ) (1561741125710,1565383780797)) (right:=powerIntervalFromScaled (27927/50000:ℚ) (1561741125710,1565383780797)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(653432486997/1000000000000:ℚ), (3277913636989/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(253233037501/50000000000:ℚ), (176975747341881/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (253233037501/50000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell21Weight58Second (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((27927/50000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (27927/50000 : ℝ)
  have h0 : (⟨(27927/50000:ℚ), (27927/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27927/50000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(148/125:ℚ), (297/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(523/125:ℚ), (1047/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(156174112571/1000000000000:ℚ), (1565383780797/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27927/50000:ℚ) (1561741125710,1565383780797)) (right:=powerIntervalFromScaled (27927/50000:ℚ) (1561741125710,1565383780797)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(156174112571/1000000000000:ℚ), (1565383780799/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(46227537321/250000000000:ℚ), (185967593159/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(48312867207921/10000000000000:ℚ), (48408562632393/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48312867207921,48408562632393)) (right:=powerIntervalFromScaled (41/25:ℚ) (48312867207921,48408562632393)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(202141036397941/10000000000000:ℚ), (101367530152231/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-100442979405811/5000000000000:ℚ), (-200281360466351/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-200281360466351/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell21Weight58Data : MinorBoxPowers := ⟨⟨(1561741125710,1565383780797),(1561741125710,1565383780797)⟩,⟨(48312867207921,48408562632393),(48312867207921,48408562632393)⟩,⟨(0,2),(0,2)⟩,⟨(9010211323339,9013373842523),(9010211323339,9013373842523)⟩,⟨(150167426084245,150262547432571),(150672026903360,150767586100824)⟩⟩

private theorem minor310Cell21Weight58 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (27927/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (27927/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(300110819/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (27927/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell21Weight58First p hp y hy)
  have boundY : minorWeight p (27927/50000 : ℝ) y (0 : ℝ)≤minorWeight p (27927/50000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (27927/50000 : ℝ) y,minorWeight_swap p (27927/50000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(27927/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell21Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell21Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (27927/50000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell21Weight58Data.range (RatInterval.point (27927/50000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((300110819/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell21Weight59Corner0 : MinorBoxPowers := ⟨⟨(1988817786781,1992852023016),(1988817786781,1992852023016)⟩,⟨(1988817786781,1992852023016),(1988817786781,1992852023016)⟩,⟨(58176560894013,58305400532730),(58176560894013,58305400532730)⟩,⟨(3000865000300,3013051613736),(3000865000300,3013051613736)⟩,⟨(217638321183603,217795070907890),(218447158963053,218604680780287)⟩⟩
private theorem minor310Cell21Weight59Corner0Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (137273593/10000000000 : ℝ)≤minorWeight p (30127/50000 : ℝ) (30127/50000 : ℝ) (86927/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (30127/50000:ℚ))
    (RatInterval.point_contains (30127/50000:ℚ)) (RatInterval.point_contains (86927/50000:ℚ))
  have h0 : (((137273593/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight59Corner0.range
    (RatInterval.point (30127/50000:ℚ)) (RatInterval.point (30127/50000:ℚ))
    (RatInterval.point (86927/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight59Corner1 : MinorBoxPowers := ⟨⟨(1988817786781,1992852023016),(1988817786781,1992852023016)⟩,⟨(58176560894013,58305400532730),(58176560894013,58305400532730)⟩,⟨(58176560894013,58305400532730),(58176560894013,58305400532730)⟩,⟨(10565302970131,10567265951411),(10565302970131,10567265951411)⟩,⟨(644519886853799,645147783178658),(646924761439551,647555564318725)⟩⟩
private theorem minor310Cell21Weight59Corner1Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (137273593/10000000000 : ℝ)≤minorWeight p (30127/50000 : ℝ) (86927/50000 : ℝ) (86927/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (30127/50000:ℚ))
    (RatInterval.point_contains (86927/50000:ℚ)) (RatInterval.point_contains (86927/50000:ℚ))
  have h0 : (((137273593/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight59Corner1.range
    (RatInterval.point (30127/50000:ℚ)) (RatInterval.point (86927/50000:ℚ))
    (RatInterval.point (86927/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight59Corner2 : MinorBoxPowers := ⟨⟨(58176560894013,58305400532730),(58176560894013,58305400532730)⟩,⟨(1988817786781,1992852023016),(1988817786781,1992852023016)⟩,⟨(58176560894013,58305400532730),(58176560894013,58305400532730)⟩,⟨(10565302970131,10567265951411),(10565302970131,10567265951411)⟩,⟨(644519886853799,645147783178658),(646924761439551,647555564318725)⟩⟩
private theorem minor310Cell21Weight59Corner2Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (137273593/10000000000 : ℝ)≤minorWeight p (86927/50000 : ℝ) (30127/50000 : ℝ) (86927/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (86927/50000:ℚ))
    (RatInterval.point_contains (30127/50000:ℚ)) (RatInterval.point_contains (86927/50000:ℚ))
  have h0 : (((137273593/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight59Corner2.range
    (RatInterval.point (86927/50000:ℚ)) (RatInterval.point (30127/50000:ℚ))
    (RatInterval.point (86927/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell21Weight59Corner3 : MinorBoxPowers := ⟨⟨(58176560894013,58305400532730),(58176560894013,58305400532730)⟩,⟨(58176560894013,58305400532730),(58176560894013,58305400532730)⟩,⟨(58176560894013,58305400532730),(58176560894013,58305400532730)⟩,⟨(37047366311905,37211640535850),(37047366311905,37211640535850)⟩,⟨(1240807101946024,1242206074459165),(1245443437232660,1246848724007782)⟩⟩
private theorem minor310Cell21Weight59Corner3Sound (p : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p) :
    (137273593/10000000000 : ℝ)≤minorWeight p (86927/50000 : ℝ) (86927/50000 : ℝ) (86927/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell21Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (86927/50000:ℚ))
    (RatInterval.point_contains (86927/50000:ℚ)) (RatInterval.point_contains (86927/50000:ℚ))
  have h0 : (((137273593/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell21Weight59Corner3.range
    (RatInterval.point (86927/50000:ℚ)) (RatInterval.point (86927/50000:ℚ))
    (RatInterval.point (86927/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell21Weight59 (p x y z : ℝ) (hp : (⟨(398/125:ℚ), (797/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(30127/50000:ℚ), (86927/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(30127/50000:ℚ), (86927/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(30127/50000:ℚ), (86927/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (137273593/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(398/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(30127/50000:ℚ), (86927/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell21Weight59Corner0Sound p hp) (minor310Cell21Weight59Corner1Sound p hp) (minor310Cell21Weight59Corner2Sound p hp) (minor310Cell21Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((120719/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((128119/150000 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (785909049/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((120719/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((128119/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1937363727/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((19631/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((31531/150000 : ℚ) : ℝ))) (hy : (((19631/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((31531/150000 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(6518713/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((19631/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((31531/150000 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((19631/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((31531/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(19631/150000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(23077681/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((167381/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((183781/150000 : ℚ) : ℝ))) (hy : (((167381/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((183781/150000 : ℚ) : ℝ))) (hz : (((167381/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((183781/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (425652697/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((118219/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((130619/150000 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1493539761/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((118219/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((130619/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1843364397/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((14881/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((36281/150000 : ℚ) : ℝ))) (hy : (((14881/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((36281/150000 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(9851341/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((14881/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((36281/150000 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((14881/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((36281/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(14881/150000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(29035439/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((160381/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((190781/150000 : ℚ) : ℝ))) (hy : (((160381/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((190781/150000 : ℚ) : ℝ))) (hz : (((160381/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((190781/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (152153509/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((38573/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((44373/50000 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1415498697/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((38573/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((44373/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (877632369/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((3377/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((13677/50000 : ℚ) : ℝ))) (hy : (((3377/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((13677/50000 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(7149269/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((3377/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((13677/50000 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((3377/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((13677/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(3377/50000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(143244171/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((51127/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((65927/50000 : ℚ) : ℝ))) (hy : (((51127/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((65927/50000 : ℚ) : ℝ))) (hz : (((51127/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((65927/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (136523821/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((113219/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((135619/150000 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (267653321/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((113219/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((135619/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1672614947/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((5381/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((45781/150000 : ℚ) : ℝ))) (hy : (((5381/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((45781/150000 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(10054487/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((5381/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((45781/150000 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((5381/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((45781/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(5381/150000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(34792239/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((146381/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((204781/150000 : ℚ) : ℝ))) (hy : (((146381/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((204781/150000 : ℚ) : ℝ))) (hz : (((146381/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((204781/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (122962397/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((110719/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((138119/150000 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1262338759/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((110719/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((138119/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (99687829/625000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((631/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((50531/150000 : ℚ) : ℝ))) (hy : (((631/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((50531/150000 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(6892811/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((631/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((50531/150000 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((631/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((50531/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(631/150000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(208671709/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((139381/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((211781/150000 : ℚ) : ℝ))) (hy : (((139381/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((211781/150000 : ℚ) : ℝ))) (hz : (((139381/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((211781/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (136125339/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((36073/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((46873/50000 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (237626989/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((36073/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((46873/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (761030963/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((18427/50000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((18427/50000 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(18508477/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((18427/50000 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((18427/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(15486723/625000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((44127/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((72927/50000 : ℚ) : ℝ))) (hy : (((44127/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((72927/50000 : ℚ) : ℝ))) (hz : (((44127/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((72927/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (468394513/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((105719/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((143119/150000 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (558001157/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((105719/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((143119/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1453443569/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((60031/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((60031/150000 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(6102807/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((60031/150000 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((60031/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(291745751/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((125381/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((225781/150000 : ℚ) : ℝ))) (hy : (((125381/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((225781/150000 : ℚ) : ℝ))) (hz : (((125381/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((225781/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (399543441/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((103219/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((145619/150000 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (209243939/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((103219/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((145619/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1388838031/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((64781/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((64781/150000 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(158521/25000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((64781/150000 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((64781/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(85250733/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((118381/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((232781/150000 : ℚ) : ℝ))) (hy : (((118381/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((232781/150000 : ℚ) : ℝ))) (hz : (((118381/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((232781/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (169150353/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((33573/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((49373/50000 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (24475073/250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((33573/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((49373/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (165994939/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23177/50000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23177/50000 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(40618023/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23177/50000 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23177/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(7920539/200000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((37127/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((79927/50000 : ℚ) : ℝ))) (hy : (((37127/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((79927/50000 : ℚ) : ℝ))) (hz : (((37127/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((79927/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (284543373/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((98219/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((150619/150000 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (228627697/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((98219/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((150619/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1270537393/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((74281/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((74281/150000 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(102799029/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((74281/150000 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((74281/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(457283169/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((104381/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((246781/150000 : ℚ) : ℝ))) (hy : (((104381/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((246781/150000 : ℚ) : ℝ))) (hz : (((104381/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((246781/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (118470579/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((95719/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((153119/150000 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (426425671/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((95719/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((153119/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1216315487/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((79031/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((79031/150000 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(128609103/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((79031/150000 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((79031/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(525215599/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((97381/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((253781/150000 : ℚ) : ℝ))) (hy : (((97381/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((253781/150000 : ℚ) : ℝ))) (hz : (((97381/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((253781/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (91060163/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((31073/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((51873/50000 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (158817637/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((31073/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((51873/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1165100141/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((27927/50000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((27927/50000 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(39793591/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((27927/50000 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((27927/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(300110819/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((398/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((797/250 : ℚ) : ℝ)))
    (hx : (((30127/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((86927/50000 : ℚ) : ℝ))) (hy : (((30127/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((86927/50000 : ℚ) : ℝ))) (hz : (((30127/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((86927/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (137273593/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell21Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell21Weight59⟩

#print axioms solution
