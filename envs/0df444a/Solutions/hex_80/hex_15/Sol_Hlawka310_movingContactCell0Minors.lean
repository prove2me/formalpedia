-- Prove2me | solution 1 for Hlawka310.movingContactCell0Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T08:09:41.360152+00:00
-- url     : https://prove2.me/submissions/d3772031-0df3-4c2d-aa1b-8e69fc01b750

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

private def minor310Cell0Weight0Corner0 : MinorBoxPowers := ⟨⟨(5464750454544,5469007480823),(5464750454544,5469007480823)⟩,⟨(9541706627491,9542283484523),(9541706627491,9542283484523)⟩,⟨(10472364045688,10472987740144),(10472364045688,10472987740144)⟩,⟨(7932593731371,7939253150571),(7932593731371,7939253150571)⟩,⟨(48010150732208,48028820013029),(48027402230886,48046082497827)⟩⟩
private theorem minor310Cell0Weight0Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (801021341/5000000000 : ℝ)≤minorWeight p (246931/300000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (246931/300000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((801021341/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight0Corner0.range
    (RatInterval.point (246931/300000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight0Corner1 : MinorBoxPowers := ⟨⟨(5464750454544,5469007480823),(5464750454544,5469007480823)⟩,⟨(10472364045688,10472987740144),(10472364045688,10472987740144)⟩,⟨(10472364045688,10472987740144),(10472364045688,10472987740144)⟩,⟨(8199740806938,8205639686621),(8199740806938,8205639686621)⟩,⟨(50988013896541,51008601853128),(51005841450577,51026441026146)⟩⟩
private theorem minor310Cell0Weight0Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (801021341/5000000000 : ℝ)≤minorWeight p (246931/300000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (246931/300000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((801021341/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight0Corner1.range
    (RatInterval.point (246931/300000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight0Corner2 : MinorBoxPowers := ⟨⟨(6546935403812,6550510095182),(6546935403812,6550510095182)⟩,⟨(9541706627491,9542283484523),(9541706627491,9542283484523)⟩,⟨(10472364045688,10472987740144),(10472364045688,10472987740144)⟩,⟨(8459093685547,8464224119620),(8459093685547,8464224119620)⟩,⟨(51479695694200,51500604665604),(51495221530695,51516140657810)⟩⟩
private theorem minor310Cell0Weight0Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (801021341/5000000000 : ℝ)≤minorWeight p (261731/300000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (261731/300000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((801021341/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight0Corner2.range
    (RatInterval.point (261731/300000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight0Corner3 : MinorBoxPowers := ⟨⟨(6546935403812,6550510095182),(6546935403812,6550510095182)⟩,⟨(10472364045688,10472987740144),(10472364045688,10472987740144)⟩,⟨(10472364045688,10472987740144),(10472364045688,10472987740144)⟩,⟨(8743971774173,8748225057846),(8743971774173,8748225057846)⟩,⟨(54541149975017,54564083520135),(54557198131775,54580142404145)⟩⟩
private theorem minor310Cell0Weight0Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (801021341/5000000000 : ℝ)≤minorWeight p (261731/300000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (261731/300000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((801021341/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight0Corner3.range
    (RatInterval.point (261731/300000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight0 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(246931/300000:ℚ), (261731/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (801021341/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight0Corner0Sound p hp) (minor310Cell0Weight0Corner1Sound p hp) (minor310Cell0Weight0Corner2Sound p hp) (minor310Cell0Weight0Corner3Sound p hp)


private def minor310Cell0Weight1Corner0 : MinorBoxPowers := ⟨⟨(9541706627491,9542283484523),(9541706627491,9542283484523)⟩,⟨(9541706627491,9542283484523),(9541706627491,9542283484523)⟩,⟨(6546935403812,6550510095182),(6546935403812,6550510095182)⟩,⟨(9671797541981,9672967021043),(9671797541981,9672967021043)⟩,⟨(48490061318675,48509036788189),(48505067898165,48524052961108)⟩⟩
private theorem minor310Cell0Weight1Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1893174423/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (261731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (261731/300000:ℚ))
  have h0 : (((1893174423/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (261731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight1Corner1 : MinorBoxPowers := ⟨⟨(9541706627491,9542283484523),(9541706627491,9542283484523)⟩,⟨(10472364045688,10472987740144),(10472364045688,10472987740144)⟩,⟨(6546935403812,6550510095182),(6546935403812,6550510095182)⟩,⟨(9997516029063,9997525027847),(9997516029063,9997525027847)⟩,⟨(51479695694200,51500604665604),(51495221530695,51516140657810)⟩⟩
private theorem minor310Cell0Weight1Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1893174423/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (261731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (261731/300000:ℚ))
  have h0 : (((1893174423/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (261731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight1Corner2 : MinorBoxPowers := ⟨⟨(10472364045688,10472987740144),(10472364045688,10472987740144)⟩,⟨(9541706627491,9542283484523),(9541706627491,9542283484523)⟩,⟨(6546935403812,6550510095182),(6546935403812,6550510095182)⟩,⟨(9997516029063,9997525027847),(9997516029063,9997525027847)⟩,⟨(51479695694200,51500604665604),(51495221530695,51516140657810)⟩⟩
private theorem minor310Cell0Weight1Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1893174423/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (261731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (261731/300000:ℚ))
  have h0 : (((1893174423/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (261731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight1Corner3 : MinorBoxPowers := ⟨⟨(10472364045688,10472987740144),(10472364045688,10472987740144)⟩,⟨(10472364045688,10472987740144),(10472364045688,10472987740144)⟩,⟨(6546935403812,6550510095182),(6546935403812,6550510095182)⟩,⟨(10332972961136,10334203783481),(10332972961136,10334203783481)⟩,⟨(54541149975017,54564083520135),(54557198131775,54580142404145)⟩⟩
private theorem minor310Cell0Weight1Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1893174423/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (261731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (261731/300000:ℚ))
  have h0 : (((1893174423/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (261731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight1 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(246931/300000:ℚ), (261731/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1893174423/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(246931/300000:ℚ), (261731/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight1Corner0Sound p hp) (minor310Cell0Weight1Corner1Sound p hp) (minor310Cell0Weight1Corner2Sound p hp) (minor310Cell0Weight1Corner3Sound p hp)


private theorem minor310Cell0Weight2First (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(33769/300000:ℚ), (57569/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (57569/300000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (57569/300000 : ℝ)
  have h2 : (⟨(57569/300000:ℚ), (57569/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (57569/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(11364128041/10000000000000:ℚ), (14977835087/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (33769/300000:ℚ) (11364128041,11463850946)) (right:=powerIntervalFromScaled (57569/300000:ℚ) (59517037465,59911340348)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(2556791552677/312500000000:ℚ), (82039530444219/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (81817329685664,82039530444219)) (right:=powerIntervalFromScaled (197/100:ℚ) (81817329685664,82039530444219)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(16365738762741/2000000000000:ℚ), (82099441784567/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3600462527803/400000000000:ℚ), (45318891865081/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(11903407493/2000000000000:ℚ), (14977835087/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (57569/300000:ℚ) (59517037465,59911340348)) (right:=powerIntervalFromScaled (57569/300000:ℚ) (59517037465,59911340348)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(122009926803/5000000000000:ℚ), (245876140789/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(44882843527143/5000000000000:ℚ), (22598440969139/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (44882843527143/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell0Weight2Second (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((57569/300000 : ℝ)^p+(197/100 : ℝ)^p) (57569/300000 : ℝ) := by
  let v0 : ℝ := (57569/300000 : ℝ)
  have h0 : (⟨(57569/300000:ℚ), (57569/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (57569/300000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(11903407493/2000000000000:ℚ), (14977835087/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (57569/300000:ℚ) (59517037465,59911340348)) (right:=powerIntervalFromScaled (57569/300000:ℚ) (59517037465,59911340348)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(2556791552677/312500000000:ℚ), (82039530444219/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (81817329685664,82039530444219)) (right:=powerIntervalFromScaled (197/100:ℚ) (81817329685664,82039530444219)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(81876846723129/10000000000000:ℚ), (82099441784567/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(90064531395441/10000000000000:ℚ), (45318891865081/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(122009926803/5000000000000:ℚ), (245876140789/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(22454663813663/2500000000000:ℚ), (22598440969139/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (22454663813663/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell0Weight2Data : MinorBoxPowers := ⟨⟨(59517037465,59911340348),(59517037465,59911340348)⟩,⟨(59517037465,59911340348),(59517037465,59911340348)⟩,⟨(81817329685664,82039530444219),(81817329685664,82039530444219)⟩,⟨(261223886993,264696590934),(261223886993,264696590934)⟩,⟨(340630454677836,340928418196497),(342186895513794,342486607449682)⟩⟩

private theorem minor310Cell0Weight2 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(33769/300000:ℚ), (57569/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(33769/300000:ℚ), (57569/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(1554157/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(33769/300000:ℚ), (57569/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(33769/300000:ℚ), (57569/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell0Weight2First p hp y hy)
  have boundY : minorWeight p (57569/300000 : ℝ) y (197/100 : ℝ)≤minorWeight p (57569/300000 : ℝ) (57569/300000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (57569/300000 : ℝ) y,minorWeight_swap p (57569/300000 : ℝ) (57569/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(57569/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell0Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell0Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (57569/300000:ℚ)) (RatInterval.point_contains (57569/300000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell0Weight2Data.range (RatInterval.point (57569/300000:ℚ)) (RatInterval.point (57569/300000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((1554157/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell0Weight3First (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(33769/300000 : ℝ)^p) (57569/300000 : ℝ) := by
  let v0 : ℝ := (33769/300000 : ℝ)
  have h0 : (⟨(33769/300000:ℚ), (33769/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (33769/300000:ℚ)
  let v2 : ℝ := (57569/300000 : ℝ)
  have h2 : (⟨(57569/300000:ℚ), (57569/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (57569/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(2556791552677/312500000000:ℚ), (90046679288349/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (81817329685664,82039530444219)) (right:=powerIntervalFromScaled (203/100:ℚ) (89792014993513,90046679288349)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(11364128041/10000000000000:ℚ), (5731925473/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (33769/300000:ℚ) (11364128041,11463850946)) (right:=powerIntervalFromScaled (33769/300000:ℚ) (11364128041,11463850946)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(16365738762741/2000000000000:ℚ), (18011628627859/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3600462527803/400000000000:ℚ), (49712095012891/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(11903407493/2000000000000:ℚ), (14977835087/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (57569/300000:ℚ) (59517037465,59911340348)) (right:=powerIntervalFromScaled (57569/300000:ℚ) (59517037465,59911340348)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(122009926803/5000000000000:ℚ), (245876140789/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(44882843527143/5000000000000:ℚ), (6198760635761/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (44882843527143/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell0Weight3Second (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((57569/300000 : ℝ)^p+(33769/300000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (57569/300000 : ℝ)
  have h0 : (⟨(57569/300000:ℚ), (57569/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (57569/300000:ℚ)
  let v2 : ℝ := (33769/300000 : ℝ)
  have h2 : (⟨(33769/300000:ℚ), (33769/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (33769/300000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(11903407493/2000000000000:ℚ), (14977835087/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (57569/300000:ℚ) (59517037465,59911340348)) (right:=powerIntervalFromScaled (57569/300000:ℚ) (59517037465,59911340348)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(11364128041/10000000000000:ℚ), (5731925473/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (33769/300000:ℚ) (11364128041,11463850946)) (right:=powerIntervalFromScaled (33769/300000:ℚ) (11364128041,11463850946)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(35440582753/5000000000000:ℚ), (35687595647/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(9746160257/1250000000000:ℚ), (78798211189/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(2556791552677/312500000000:ℚ), (82039530444219/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (81817329685664,82039530444219)) (right:=powerIntervalFromScaled (197/100:ℚ) (81817329685664,82039530444219)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(167725525855611/5000000000000:ℚ), (13467609317723/400000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-336612263661019/10000000000000:ℚ), (-335372253500033/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-335372253500033/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell0Weight3Data : MinorBoxPowers := ⟨⟨(59517037465,59911340348),(59517037465,59911340348)⟩,⟨(81817329685664,82039530444219),(81817329685664,82039530444219)⟩,⟨(11364128041,11463850946),(11364128041,11463850946)⟩,⟨(3416623765161,3429943947180),(3416623765161,3429943947180)⟩,⟨(340294729040159,340592315654773),(341848493816122,342147825461063)⟩⟩

private theorem minor310Cell0Weight3 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(33769/300000:ℚ), (57569/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(33769/300000:ℚ), (57569/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(33769/300000 : ℝ)^p) : minorWeight p x y z≤(25198333/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(33769/300000:ℚ), (57569/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(33769/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell0Weight3First p hp y hy)
  have boundY : minorWeight p (57569/300000 : ℝ) y (33769/300000 : ℝ)≤minorWeight p (57569/300000 : ℝ) (197/100 : ℝ) (33769/300000 : ℝ) := by
    rw [minorWeight_swap p (57569/300000 : ℝ) y,minorWeight_swap p (57569/300000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(57569/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell0Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell0Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (57569/300000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (33769/300000:ℚ))
  have exactUpper : ((minor310Cell0Weight3Data.range (RatInterval.point (57569/300000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (33769/300000:ℚ))).hi:ℝ)≤
      (((25198333/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell0Weight4Corner0 : MinorBoxPowers := ⟨⟨(13345404104651,13350374461931),(13345404104651,13350374461931)⟩,⟨(13345404104651,13350374461931),(13345404104651,13350374461931)⟩,⟨(17913369005478,17926848677498),(17913369005478,17926848677498)⟩,⟨(12272840722587,12281984209322),(12272840722587,12281984209322)⟩,⟨(122821695116830,122898060803344),(122929891436944,123006351237276)⟩⟩
private theorem minor310Cell0Weight4Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (449547529/5000000000 : ℝ)≤minorWeight p (329269/300000 : ℝ) (329269/300000 : ℝ) (362069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (329269/300000:ℚ))
    (RatInterval.point_contains (329269/300000:ℚ)) (RatInterval.point_contains (362069/300000:ℚ))
  have h0 : (((449547529/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight4Corner0.range
    (RatInterval.point (329269/300000:ℚ)) (RatInterval.point (329269/300000:ℚ))
    (RatInterval.point (362069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight4Corner1 : MinorBoxPowers := ⟨⟨(13345404104651,13350374461931),(13345404104651,13350374461931)⟩,⟨(17913369005478,17926848677498),(17913369005478,17926848677498)⟩,⟨(17913369005478,17926848677498),(17913369005478,17926848677498)⟩,⟨(13624157186195,13639487253650),(13624157186195,13639487253650)⟩,⟨(144644876045100,144740676791618),(144802461428513,144898405646326)⟩⟩
private theorem minor310Cell0Weight4Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (449547529/5000000000 : ℝ)≤minorWeight p (329269/300000 : ℝ) (362069/300000 : ℝ) (362069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (329269/300000:ℚ))
    (RatInterval.point_contains (362069/300000:ℚ)) (RatInterval.point_contains (362069/300000:ℚ))
  have h0 : (((449547529/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight4Corner1.range
    (RatInterval.point (329269/300000:ℚ)) (RatInterval.point (362069/300000:ℚ))
    (RatInterval.point (362069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight4Corner2 : MinorBoxPowers := ⟨⟨(17913369005478,17926848677498),(17913369005478,17926848677498)⟩,⟨(13345404104651,13350374461931),(13345404104651,13350374461931)⟩,⟨(17913369005478,17926848677498),(17913369005478,17926848677498)⟩,⟨(13624157186195,13639487253650),(13624157186195,13639487253650)⟩,⟨(144644876045100,144740676791618),(144802461428513,144898405646326)⟩⟩
private theorem minor310Cell0Weight4Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (449547529/5000000000 : ℝ)≤minorWeight p (362069/300000 : ℝ) (329269/300000 : ℝ) (362069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (362069/300000:ℚ))
    (RatInterval.point_contains (329269/300000:ℚ)) (RatInterval.point_contains (362069/300000:ℚ))
  have h0 : (((449547529/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight4Corner2.range
    (RatInterval.point (362069/300000:ℚ)) (RatInterval.point (329269/300000:ℚ))
    (RatInterval.point (362069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight4Corner3 : MinorBoxPowers := ⟨⟨(17913369005478,17926848677498),(17913369005478,17926848677498)⟩,⟨(17913369005478,17926848677498),(17913369005478,17926848677498)⟩,⟨(17913369005478,17926848677498),(17913369005478,17926848677498)⟩,⟨(15124262037602,15147032382707),(15124262037602,15147032382707)⟩,⟨(167886928560209,168004326745118),(168098897025374,168216496033101)⟩⟩
private theorem minor310Cell0Weight4Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (449547529/5000000000 : ℝ)≤minorWeight p (362069/300000 : ℝ) (362069/300000 : ℝ) (362069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (362069/300000:ℚ))
    (RatInterval.point_contains (362069/300000:ℚ)) (RatInterval.point_contains (362069/300000:ℚ))
  have h0 : (((449547529/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight4Corner3.range
    (RatInterval.point (362069/300000:ℚ)) (RatInterval.point (362069/300000:ℚ))
    (RatInterval.point (362069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight4 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(329269/300000:ℚ), (362069/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(329269/300000:ℚ), (362069/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(329269/300000:ℚ), (362069/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (449547529/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(329269/300000:ℚ), (362069/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight4Corner0Sound p hp) (minor310Cell0Weight4Corner1Sound p hp) (minor310Cell0Weight4Corner2Sound p hp) (minor310Cell0Weight4Corner3Sound p hp)


private def minor310Cell0Weight5Corner0 : MinorBoxPowers := ⟨⟨(5128544227850,5132959340323),(5128544227850,5132959340323)⟩,⟨(9097864475505,9098972998003),(9097864475505,9098972998003)⟩,⟨(10959617485389,10960913374664),(10959617485389,10960913374664)⟩,⟨(7625170659708,7632664975980),(7625170659708,7632664975980)⟩,⟨(47088294649564,47106379122811),(47109683570049,47127781561633)⟩⟩
private theorem minor310Cell0Weight5Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1532179829/10000000000 : ℝ)≤minorWeight p (241931/300000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (241931/300000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1532179829/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight5Corner0.range
    (RatInterval.point (241931/300000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight5Corner1 : MinorBoxPowers := ⟨⟨(5128544227850,5132959340323),(5128544227850,5132959340323)⟩,⟨(10959617485389,10960913374664),(10959617485389,10960913374664)⟩,⟨(10959617485389,10960913374664),(10959617485389,10960913374664)⟩,⟨(8147528148457,8153578177001),(8147528148457,8153578177001)⟩,⟨(53072058217795,53094014765886),(53095122473024,53117094282447)⟩⟩
private theorem minor310Cell0Weight5Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1532179829/10000000000 : ℝ)≤minorWeight p (241931/300000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (241931/300000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1532179829/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight5Corner1.range
    (RatInterval.point (241931/300000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight5Corner2 : MinorBoxPowers := ⟨⟨(6943009319116,6946274462301),(6943009319116,6946274462301)⟩,⟨(9097864475505,9098972998003),(9097864475505,9098972998003)⟩,⟨(10959617485389,10960913374664),(10959617485389,10960913374664)⟩,⟨(8492572555061,8497601681227),(8492572555061,8497601681227)⟩,⟨(52916508629407,52938362317227),(52935148419672,52957014427452)⟩⟩
private theorem minor310Cell0Weight5Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1532179829/10000000000 : ℝ)≤minorWeight p (266731/300000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (266731/300000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1532179829/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight5Corner2.range
    (RatInterval.point (266731/300000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight5Corner3 : MinorBoxPowers := ⟨⟨(6943009319116,6946274462301),(6943009319116,6946274462301)⟩,⟨(10959617485389,10960913374664),(10959617485389,10960913374664)⟩,⟨(10959617485389,10960913374664),(10959617485389,10960913374664)⟩,⟨(9074350861523,9077544978451),(9074350861523,9077544978451)⟩,⟨(59178862940377,59204943922663),(59199008411925,59225103268096)⟩⟩
private theorem minor310Cell0Weight5Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1532179829/10000000000 : ℝ)≤minorWeight p (266731/300000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (266731/300000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1532179829/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight5Corner3.range
    (RatInterval.point (266731/300000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight5 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(241931/300000:ℚ), (266731/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1532179829/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight5Corner0Sound p hp) (minor310Cell0Weight5Corner1Sound p hp) (minor310Cell0Weight5Corner2Sound p hp) (minor310Cell0Weight5Corner3Sound p hp)


private def minor310Cell0Weight6Corner0 : MinorBoxPowers := ⟨⟨(9097864475505,9098972998003),(9097864475505,9098972998003)⟩,⟨(9097864475505,9098972998003),(9097864475505,9098972998003)⟩,⟨(6943009319116,6946274462301),(6943009319116,6946274462301)⟩,⟨(9349577572495,9351856095880),(9349577572495,9351856095880)⟩,⟨(46940087610716,46958078479620),(46957259895630,46975261604239)⟩⟩
private theorem minor310Cell0Weight6Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1801922331/10000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (266731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (266731/300000:ℚ))
  have h0 : (((1801922331/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (266731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight6Corner1 : MinorBoxPowers := ⟨⟨(9097864475505,9098972998003),(9097864475505,9098972998003)⟩,⟨(10959617485389,10960913374664),(10959617485389,10960913374664)⟩,⟨(6943009319116,6946274462301),(6943009319116,6946274462301)⟩,⟨(9990064465128,9990100445622),(9990064465128,9990100445622)⟩,⟨(52916508629407,52938362317227),(52935148419672,52957014427452)⟩⟩
private theorem minor310Cell0Weight6Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1801922331/10000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (266731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (266731/300000:ℚ))
  have h0 : (((1801922331/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (266731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight6Corner2 : MinorBoxPowers := ⟨⟨(10959617485389,10960913374664),(10959617485389,10960913374664)⟩,⟨(9097864475505,9098972998003),(9097864475505,9098972998003)⟩,⟨(6943009319116,6946274462301),(6943009319116,6946274462301)⟩,⟨(9990064465128,9990100445622),(9990064465128,9990100445622)⟩,⟨(52916508629407,52938362317227),(52935148419672,52957014427452)⟩⟩
private theorem minor310Cell0Weight6Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1801922331/10000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (266731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (266731/300000:ℚ))
  have h0 : (((1801922331/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (266731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight6Corner3 : MinorBoxPowers := ⟨⟨(10959617485389,10960913374664),(10959617485389,10960913374664)⟩,⟨(10959617485389,10960913374664),(10959617485389,10960913374664)⟩,⟨(6943009319116,6946274462301),(6943009319116,6946274462301)⟩,⟨(10671903618957,10674427506870),(10671903618957,10674427506870)⟩,⟨(59178862940377,59204943922663),(59199008411925,59225103268096)⟩⟩
private theorem minor310Cell0Weight6Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1801922331/10000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (266731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (266731/300000:ℚ))
  have h0 : (((1801922331/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (266731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight6 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(241931/300000:ℚ), (266731/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1801922331/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(241931/300000:ℚ), (266731/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight6Corner0Sound p hp) (minor310Cell0Weight6Corner1Sound p hp) (minor310Cell0Weight6Corner2Sound p hp) (minor310Cell0Weight6Corner3Sound p hp)


private theorem minor310Cell0Weight7First (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(24269/300000:ℚ), (67069/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (67069/300000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (67069/300000 : ℝ)
  have h2 : (⟨(67069/300000:ℚ), (67069/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (67069/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(4075835671/10000000000000:ℚ), (24048156819/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (24269/300000:ℚ) (4075835671,4117038646)) (right:=powerIntervalFromScaled (67069/300000:ℚ) (95617941307,96192627276)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1219004724449/156250000000:ℚ), (78223378558417/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (78016302364736,78223378558417)) (right:=powerIntervalFromScaled (97/50:ℚ) (78016302364736,78223378558417)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(78020378200407/10000000000000:ℚ), (78319571185693/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(85822416020447/10000000000000:ℚ), (43232403294503/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(95617941307/10000000000000:ℚ), (24048156819/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (67069/300000:ℚ) (95617941307,96192627276)) (right:=powerIntervalFromScaled (67069/300000:ℚ) (95617941307,96192627276)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(196016779679/5000000000000:ℚ), (394774542341/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(42713820739053/5000000000000:ℚ), (5379548314353/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (42713820739053/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell0Weight7Second (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((67069/300000 : ℝ)^p+(97/50 : ℝ)^p) (67069/300000 : ℝ) := by
  let v0 : ℝ := (67069/300000 : ℝ)
  have h0 : (⟨(67069/300000:ℚ), (67069/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (67069/300000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(95617941307/10000000000000:ℚ), (24048156819/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (67069/300000:ℚ) (95617941307,96192627276)) (right:=powerIntervalFromScaled (67069/300000:ℚ) (95617941307,96192627276)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(1219004724449/156250000000:ℚ), (78223378558417/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (78016302364736,78223378558417)) (right:=powerIntervalFromScaled (97/50:ℚ) (78016302364736,78223378558417)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(78111920306043/10000000000000:ℚ), (78319571185693/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(85923112336647/10000000000000:ℚ), (43232403294503/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(196016779679/5000000000000:ℚ), (394774542341/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(42764168897153/5000000000000:ℚ), (5379548314353/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (42764168897153/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell0Weight7Data : MinorBoxPowers := ⟨⟨(95617941307,96192627276),(95617941307,96192627276)⟩,⟨(95617941307,96192627276),(95617941307,96192627276)⟩,⟨(78016302364736,78223378558417),(78016302364736,78223378558417)⟩,⟨(365996112552,370408776145),(365996112552,370408776145)⟩,⟨(315030437785651,315299903065909),(316438659258139,316709679141007)⟩⟩

private theorem minor310Cell0Weight7 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(24269/300000:ℚ), (67069/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(24269/300000:ℚ), (67069/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(11757873/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(24269/300000:ℚ), (67069/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(24269/300000:ℚ), (67069/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell0Weight7First p hp y hy)
  have boundY : minorWeight p (67069/300000 : ℝ) y (97/50 : ℝ)≤minorWeight p (67069/300000 : ℝ) (67069/300000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (67069/300000 : ℝ) y,minorWeight_swap p (67069/300000 : ℝ) (67069/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(67069/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell0Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell0Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (67069/300000:ℚ)) (RatInterval.point_contains (67069/300000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell0Weight7Data.range (RatInterval.point (67069/300000:ℚ)) (RatInterval.point (67069/300000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((11757873/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell0Weight8First (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(24269/300000 : ℝ)^p) (67069/300000 : ℝ) := by
  let v0 : ℝ := (24269/300000 : ℝ)
  have h0 : (⟨(24269/300000:ℚ), (24269/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (24269/300000:ℚ)
  let v2 : ℝ := (67069/300000 : ℝ)
  have h2 : (⟨(67069/300000:ℚ), (67069/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (67069/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1219004724449/156250000000:ℚ), (94241860665279/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (78016302364736,78223378558417)) (right:=powerIntervalFromScaled (103/50:ℚ) (93969817443124,94241860665279)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(4075835671/10000000000000:ℚ), (2058519323/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (24269/300000:ℚ) (4075835671,4117038646)) (right:=powerIntervalFromScaled (24269/300000:ℚ) (4075835671,4117038646)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(78020378200407/10000000000000:ℚ), (3769839108157/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(85822416020447/10000000000000:ℚ), (52023779692567/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(95617941307/10000000000000:ℚ), (24048156819/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (67069/300000:ℚ) (95617941307,96192627276)) (right:=powerIntervalFromScaled (67069/300000:ℚ) (95617941307,96192627276)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(196016779679/5000000000000:ℚ), (394774542341/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(42713820739053/5000000000000:ℚ), (6478470364111/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (42713820739053/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell0Weight8Second (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((67069/300000 : ℝ)^p+(24269/300000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (67069/300000 : ℝ)
  have h0 : (⟨(67069/300000:ℚ), (67069/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (67069/300000:ℚ)
  let v2 : ℝ := (24269/300000 : ℝ)
  have h2 : (⟨(24269/300000:ℚ), (24269/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (24269/300000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(95617941307/10000000000000:ℚ), (24048156819/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (67069/300000:ℚ) (95617941307,96192627276)) (right:=powerIntervalFromScaled (67069/300000:ℚ) (95617941307,96192627276)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(4075835671/10000000000000:ℚ), (2058519323/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (24269/300000:ℚ) (4075835671,4117038646)) (right:=powerIntervalFromScaled (24269/300000:ℚ) (4075835671,4117038646)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(49846888489/5000000000000:ℚ), (50154832961/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(4386526187/400000000000:ℚ), (55370935589/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1219004724449/156250000000:ℚ), (78223378558417/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (78016302364736,78223378558417)) (right:=powerIntervalFromScaled (97/50:ℚ) (78016302364736,78223378558417)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(319866839695417/10000000000000:ℚ), (10032148300117/312500000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-320919082449069/10000000000000:ℚ), (-319756097824239/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-319756097824239/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell0Weight8Data : MinorBoxPowers := ⟨⟨(95617941307,96192627276),(95617941307,96192627276)⟩,⟨(78016302364736,78223378558417),(78016302364736,78223378558417)⟩,⟨(4075835671,4117038646),(4075835671,4117038646)⟩,⟨(3976228612418,3989537364693),(3976228612418,3989537364693)⟩,⟨(314412144952971,314680928163348),(315815642781960,316085974695150)⟩⟩

private theorem minor310Cell0Weight8 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(24269/300000:ℚ), (67069/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(24269/300000:ℚ), (67069/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(24269/300000 : ℝ)^p) : minorWeight p x y z≤(126888781/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(24269/300000:ℚ), (67069/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(24269/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell0Weight8First p hp y hy)
  have boundY : minorWeight p (67069/300000 : ℝ) y (24269/300000 : ℝ)≤minorWeight p (67069/300000 : ℝ) (97/50 : ℝ) (24269/300000 : ℝ) := by
    rw [minorWeight_swap p (67069/300000 : ℝ) y,minorWeight_swap p (67069/300000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(67069/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell0Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell0Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (67069/300000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (24269/300000:ℚ))
  have exactUpper : ((minor310Cell0Weight8Data.range (RatInterval.point (67069/300000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (24269/300000:ℚ))).hi:ℝ)≤
      (((126888781/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell0Weight9Corner0 : MinorBoxPowers := ⟨⟨(11663692057290,11666008405760),(11663692057290,11666008405760)⟩,⟨(11663692057290,11666008405760),(11663692057290,11666008405760)⟩,⟨(20148998740403,20167220877213),(20148998740403,20167220877213)⟩,⟨(11154035744461,11158466451136),(11154035744461,11158466451136)⟩,⟨(117657228492145,117729129784154),(117760996204516,117832986652513)⟩⟩
private theorem minor310Cell0Weight9Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (100266357/1250000000 : ℝ)≤minorWeight p (315269/300000 : ℝ) (315269/300000 : ℝ) (376069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (315269/300000:ℚ))
    (RatInterval.point_contains (315269/300000:ℚ)) (RatInterval.point_contains (376069/300000:ℚ))
  have h0 : (((100266357/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight9Corner0.range
    (RatInterval.point (315269/300000:ℚ)) (RatInterval.point (315269/300000:ℚ))
    (RatInterval.point (376069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight9Corner1 : MinorBoxPowers := ⟨⟨(11663692057290,11666008405760),(11663692057290,11666008405760)⟩,⟨(20148998740403,20167220877213),(20148998740403,20167220877213)⟩,⟨(20148998740403,20167220877213),(20148998740403,20167220877213)⟩,⟨(13541816500643,13556755070721),(13541816500643,13556755070721)⟩,⟨(158672242104710,158780975476503),(158870833208233,158979751947834)⟩⟩
private theorem minor310Cell0Weight9Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (100266357/1250000000 : ℝ)≤minorWeight p (315269/300000 : ℝ) (376069/300000 : ℝ) (376069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (315269/300000:ℚ))
    (RatInterval.point_contains (376069/300000:ℚ)) (RatInterval.point_contains (376069/300000:ℚ))
  have h0 : (((100266357/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight9Corner1.range
    (RatInterval.point (315269/300000:ℚ)) (RatInterval.point (376069/300000:ℚ))
    (RatInterval.point (376069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight9Corner2 : MinorBoxPowers := ⟨⟨(20148998740403,20167220877213),(20148998740403,20167220877213)⟩,⟨(11663692057290,11666008405760),(11663692057290,11666008405760)⟩,⟨(20148998740403,20167220877213),(20148998740403,20167220877213)⟩,⟨(13541816500643,13556755070721),(13541816500643,13556755070721)⟩,⟨(158672242104710,158780975476503),(158870833208233,158979751947834)⟩⟩
private theorem minor310Cell0Weight9Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (100266357/1250000000 : ℝ)≤minorWeight p (376069/300000 : ℝ) (315269/300000 : ℝ) (376069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (376069/300000:ℚ))
    (RatInterval.point_contains (315269/300000:ℚ)) (RatInterval.point_contains (376069/300000:ℚ))
  have h0 : (((100266357/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight9Corner2.range
    (RatInterval.point (376069/300000:ℚ)) (RatInterval.point (315269/300000:ℚ))
    (RatInterval.point (376069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight9Corner3 : MinorBoxPowers := ⟨⟨(20148998740403,20167220877213),(20148998740403,20167220877213)⟩,⟨(20148998740403,20167220877213),(20148998740403,20167220877213)⟩,⟨(20148998740403,20167220877213),(20148998740403,20167220877213)⟩,⟨(16440757259377,16470507739782),(16440757259377,16470507739782)⟩,⟨(204499893491047,204652899024044),(204810216207588,204963530941930)⟩⟩
private theorem minor310Cell0Weight9Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (100266357/1250000000 : ℝ)≤minorWeight p (376069/300000 : ℝ) (376069/300000 : ℝ) (376069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (376069/300000:ℚ))
    (RatInterval.point_contains (376069/300000:ℚ)) (RatInterval.point_contains (376069/300000:ℚ))
  have h0 : (((100266357/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight9Corner3.range
    (RatInterval.point (376069/300000:ℚ)) (RatInterval.point (376069/300000:ℚ))
    (RatInterval.point (376069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight9 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(315269/300000:ℚ), (376069/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(315269/300000:ℚ), (376069/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(315269/300000:ℚ), (376069/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (100266357/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(315269/300000:ℚ), (376069/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight9Corner0Sound p hp) (minor310Cell0Weight9Corner1Sound p hp) (minor310Cell0Weight9Corner2Sound p hp) (minor310Cell0Weight9Corner3Sound p hp)


private def minor310Cell0Weight10Corner0 : MinorBoxPowers := ⟨⟨(4806644069507,4811183943968),(4806644069507,4811183943968)⟩,⟨(8668230781737,8669827406705),(8668230781737,8669827406705)⟩,⟨(11462002540626,11464020804909),(11462002540626,11464020804909)⟩,⟨(7324271266571,7332539391083),(7324271266571,7332539391083)⟩,⟨(46309550865184,46327144802266),(46334956475369,46352566364675)⟩⟩
private theorem minor310Cell0Weight10Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (146051453/1000000000 : ℝ)≤minorWeight p (78977/100000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (78977/100000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((146051453/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight10Corner0.range
    (RatInterval.point (78977/100000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight10Corner1 : MinorBoxPowers := ⟨⟨(4806644069507,4811183943968),(4806644069507,4811183943968)⟩,⟨(11462002540626,11464020804909),(11462002540626,11464020804909)⟩,⟨(11462002540626,11464020804909),(11462002540626,11464020804909)⟩,⟨(8089935949273,8096151297370),(8089935949273,8096151297370)⟩,⟨(55338800085388,55362268223178),(55367511991393,55390999425585)⟩⟩
private theorem minor310Cell0Weight10Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (146051453/1000000000 : ℝ)≤minorWeight p (78977/100000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (78977/100000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((146051453/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight10Corner1.range
    (RatInterval.point (78977/100000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight10Corner2 : MinorBoxPowers := ⟨⟨(7355016679169,7357928955718),(7355016679169,7357928955718)⟩,⟨(8668230781737,8669827406705),(8668230781737,8669827406705)⟩,⟨(11462002540626,11464020804909),(11462002540626,11464020804909)⟩,⟨(8520626323458,8525570191019),(8520626323458,8525570191019)⟩,⟨(54519808458763,54542727740143),(54541528260418,54564462058384)⟩⟩
private theorem minor310Cell0Weight10Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (146051453/1000000000 : ℝ)≤minorWeight p (90577/100000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (90577/100000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((146051453/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight10Corner2.range
    (RatInterval.point (90577/100000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight10Corner3 : MinorBoxPowers := ⟨⟨(7355016679169,7357928955718),(7355016679169,7357928955718)⟩,⟨(11462002540626,11464020804909),(11462002540626,11464020804909)⟩,⟨(11462002540626,11464020804909),(11462002540626,11464020804909)⟩,⟨(9411355573226,9413424528858),(9411355573226,9413424528858)⟩,⟨(64132273348948,64161815495061),(64156963305889,64186522947924)⟩⟩
private theorem minor310Cell0Weight10Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (146051453/1000000000 : ℝ)≤minorWeight p (90577/100000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (90577/100000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((146051453/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight10Corner3.range
    (RatInterval.point (90577/100000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight10 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(78977/100000:ℚ), (90577/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (146051453/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight10Corner0Sound p hp) (minor310Cell0Weight10Corner1Sound p hp) (minor310Cell0Weight10Corner2Sound p hp) (minor310Cell0Weight10Corner3Sound p hp)


private def minor310Cell0Weight11Corner0 : MinorBoxPowers := ⟨⟨(8668230781737,8669827406705),(8668230781737,8669827406705)⟩,⟨(8668230781737,8669827406705),(8668230781737,8669827406705)⟩,⟨(7355016679169,7357928955718),(7355016679169,7357928955718)⟩,⟨(9033321026014,9036649076348),(9033321026014,9036649076348)⟩,⟨(45547661940085,45564779100423),(45566555775934,45583684721707)⟩⟩
private theorem minor310Cell0Weight11Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1716374243/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (90577/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (90577/100000:ℚ))
  have h0 : (((1716374243/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (90577/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight11Corner1 : MinorBoxPowers := ⟨⟨(8668230781737,8669827406705),(8668230781737,8669827406705)⟩,⟨(11462002540626,11464020804909),(11462002540626,11464020804909)⟩,⟨(7355016679169,7357928955718),(7355016679169,7357928955718)⟩,⟨(9977646355510,9977727256717),(9977646355510,9977727256717)⟩,⟨(54519808458763,54542727740143),(54541528260418,54564462058384)⟩⟩
private theorem minor310Cell0Weight11Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1716374243/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (90577/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (90577/100000:ℚ))
  have h0 : (((1716374243/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (90577/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight11Corner2 : MinorBoxPowers := ⟨⟨(11462002540626,11464020804909),(11462002540626,11464020804909)⟩,⟨(8668230781737,8669827406705),(8668230781737,8669827406705)⟩,⟨(7355016679169,7357928955718),(7355016679169,7357928955718)⟩,⟨(9977646355510,9977727256717),(9977646355510,9977727256717)⟩,⟨(54519808458763,54542727740143),(54541528260418,54564462058384)⟩⟩
private theorem minor310Cell0Weight11Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1716374243/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (90577/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (90577/100000:ℚ))
  have h0 : (((1716374243/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (90577/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight11Corner3 : MinorBoxPowers := ⟨⟨(11462002540626,11464020804909),(11462002540626,11464020804909)⟩,⟨(11462002540626,11464020804909),(11462002540626,11464020804909)⟩,⟨(7355016679169,7357928955718),(7355016679169,7357928955718)⟩,⟨(11016809479741,11020689567985),(11016809479741,11020689567985)⟩,⟨(64132273348948,64161815495061),(64156963305889,64186522947924)⟩⟩
private theorem minor310Cell0Weight11Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1716374243/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (90577/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (90577/100000:ℚ))
  have h0 : (((1716374243/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (90577/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight11 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(78977/100000:ℚ), (90577/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1716374243/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(78977/100000:ℚ), (90577/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight11Corner0Sound p hp) (minor310Cell0Weight11Corner1Sound p hp) (minor310Cell0Weight11Corner2Sound p hp) (minor310Cell0Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell0Weight12First (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(4923/100000:ℚ), (25523/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (25523/100000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (25523/100000 : ℝ)
  have h2 : (⟨(25523/100000:ℚ), (25523/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25523/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(872331207/10000000000000:ℚ), (7252009057/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4923/100000:ℚ) (872331207,882901982)) (right:=powerIntervalFromScaled (25523/100000:ℚ) (144250079225,145040181140)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(14867345502839/2000000000000:ℚ), (1490587818047/200000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (74336727514195,74529390902350)) (right:=powerIntervalFromScaled (191/100:ℚ) (74336727514195,74529390902350)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(37168799922701/5000000000000:ℚ), (7467443108349/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(40885679914971/5000000000000:ℚ), (82440571916173/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(5770003169/400000000000:ℚ), (7252009057/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25523/100000:ℚ) (144250079225,145040181140)) (right:=powerIntervalFromScaled (25523/100000:ℚ) (144250079225,145040181140)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(295712662411/5000000000000:ℚ), (595244903399/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(81176114926543/10000000000000:ℚ), (81849146591351/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (81176114926543/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell0Weight12Second (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((25523/100000 : ℝ)^p+(191/100 : ℝ)^p) (25523/100000 : ℝ) := by
  let v0 : ℝ := (25523/100000 : ℝ)
  have h0 : (⟨(25523/100000:ℚ), (25523/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25523/100000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(5770003169/400000000000:ℚ), (7252009057/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25523/100000:ℚ) (144250079225,145040181140)) (right:=powerIntervalFromScaled (25523/100000:ℚ) (144250079225,145040181140)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(14867345502839/2000000000000:ℚ), (1490587818047/200000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (74336727514195,74529390902350)) (right:=powerIntervalFromScaled (191/100:ℚ) (74336727514195,74529390902350)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3724048879671/500000000000:ℚ), (7467443108349/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(40964537676381/5000000000000:ℚ), (82440571916173/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(295712662411/5000000000000:ℚ), (595244903399/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(81333830449363/10000000000000:ℚ), (81849146591351/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (81333830449363/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell0Weight12Data : MinorBoxPowers := ⟨⟨(144250079225,145040181140),(144250079225,145040181140)⟩,⟨(144250079225,145040181140),(144250079225,145040181140)⟩,⟨(74336727514195,74529390902350),(74336727514195,74529390902350)⟩,⟨(490348937738,495735231601),(490348937738,495735231601)⟩,⟨(291202645387543,291446048649114),(292475212251392,292719995513582)⟩⟩

private theorem minor310Cell0Weight12 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4923/100000:ℚ), (25523/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(4923/100000:ℚ), (25523/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(17023721/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(4923/100000:ℚ), (25523/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(4923/100000:ℚ), (25523/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell0Weight12First p hp y hy)
  have boundY : minorWeight p (25523/100000 : ℝ) y (191/100 : ℝ)≤minorWeight p (25523/100000 : ℝ) (25523/100000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (25523/100000 : ℝ) y,minorWeight_swap p (25523/100000 : ℝ) (25523/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(25523/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell0Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell0Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (25523/100000:ℚ)) (RatInterval.point_contains (25523/100000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell0Weight12Data.range (RatInterval.point (25523/100000:ℚ)) (RatInterval.point (25523/100000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((17023721/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell0Weight13First (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(4923/100000 : ℝ)^p) (25523/100000 : ℝ) := by
  let v0 : ℝ := (4923/100000 : ℝ)
  have h0 : (⟨(4923/100000:ℚ), (4923/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4923/100000:ℚ)
  let v2 : ℝ := (25523/100000 : ℝ)
  have h2 : (⟨(25523/100000:ℚ), (25523/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25523/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(14867345502839/2000000000000:ℚ), (4928378751069/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (74336727514195,74529390902350)) (right:=powerIntervalFromScaled (209/100:ℚ) (98277361204540,98567575021380)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(872331207/10000000000000:ℚ), (441450991/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4923/100000:ℚ) (872331207,882901982)) (right:=powerIntervalFromScaled (4923/100000:ℚ) (872331207,882901982)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(37168799922701/5000000000000:ℚ), (49284228961681/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(40885679914971/5000000000000:ℚ), (850152949589/78125000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(5770003169/400000000000:ℚ), (7252009057/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25523/100000:ℚ) (144250079225,145040181140)) (right:=powerIntervalFromScaled (25523/100000:ℚ) (144250079225,145040181140)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(295712662411/5000000000000:ℚ), (595244903399/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(81176114926543/10000000000000:ℚ), (10822815222257/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (81176114926543/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell0Weight13Second (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((25523/100000 : ℝ)^p+(4923/100000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (25523/100000 : ℝ)
  have h0 : (⟨(25523/100000:ℚ), (25523/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25523/100000:ℚ)
  let v2 : ℝ := (4923/100000 : ℝ)
  have h2 : (⟨(4923/100000:ℚ), (4923/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4923/100000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(5770003169/400000000000:ℚ), (7252009057/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25523/100000:ℚ) (144250079225,145040181140)) (right:=powerIntervalFromScaled (25523/100000:ℚ) (144250079225,145040181140)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(872331207/10000000000000:ℚ), (441450991/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4923/100000:ℚ) (872331207,882901982)) (right:=powerIntervalFromScaled (4923/100000:ℚ) (872331207,882901982)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(2267537663/156250000000:ℚ), (72961541561/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(6385386059/400000000000:ℚ), (161099083767/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(14867345502839/2000000000000:ℚ), (1490587818047/200000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (74336727514195,74529390902350)) (right:=powerIntervalFromScaled (191/100:ℚ) (74336727514195,74529390902350)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(304780582808199/10000000000000:ℚ), (61173724052649/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-30570898561177/1000000000000:ℚ), (-19038717732777/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-19038717732777/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell0Weight13Data : MinorBoxPowers := ⟨⟨(144250079225,145040181140),(144250079225,145040181140)⟩,⟨(74336727514195,74529390902350),(74336727514195,74529390902350)⟩,⟨(872331207,882901982),(872331207,882901982)⟩,⟨(4523904796753,4536924963446),(4523904796753,4536924963446)⟩,⟨(290264758902677,290507145981455),(291530566266274,291774325001035)⟩⟩

private theorem minor310Cell0Weight13 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4923/100000:ℚ), (25523/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(4923/100000:ℚ), (25523/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(4923/100000 : ℝ)^p) : minorWeight p x y z≤(15630299/1000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(4923/100000:ℚ), (25523/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(4923/100000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell0Weight13First p hp y hy)
  have boundY : minorWeight p (25523/100000 : ℝ) y (4923/100000 : ℝ)≤minorWeight p (25523/100000 : ℝ) (191/100 : ℝ) (4923/100000 : ℝ) := by
    rw [minorWeight_swap p (25523/100000 : ℝ) y,minorWeight_swap p (25523/100000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(25523/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell0Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell0Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (25523/100000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (4923/100000:ℚ))
  have exactUpper : ((minor310Cell0Weight13Data.range (RatInterval.point (25523/100000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (4923/100000:ℚ))).hi:ℝ)≤
      (((15630299/1000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell0Weight14Corner0 : MinorBoxPowers := ⟨⟨(10131713317313,10131884385797),(10131713317313,10131884385797)⟩,⟨(10131713317313,10131884385797),(10131713317313,10131884385797)⟩,⟨(22566414702654,22590125602498),(22566414702654,22590125602498)⟩,⟨(10093296252827,10093637095367),(10093296252827,10093637095367)⟩,⟨(114737068261059,114806469968821),(114845174671313,114914668589733)⟩⟩
private theorem minor310Cell0Weight14Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (718615411/10000000000 : ℝ)≤minorWeight p (100423/100000 : ℝ) (100423/100000 : ℝ) (130023/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (100423/100000:ℚ))
    (RatInterval.point_contains (100423/100000:ℚ)) (RatInterval.point_contains (130023/100000:ℚ))
  have h0 : (((718615411/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight14Corner0.range
    (RatInterval.point (100423/100000:ℚ)) (RatInterval.point (100423/100000:ℚ))
    (RatInterval.point (130023/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight14Corner1 : MinorBoxPowers := ⟨⟨(10131713317313,10131884385797),(10131713317313,10131884385797)⟩,⟨(22566414702654,22590125602498),(22566414702654,22590125602498)⟩,⟨(22566414702654,22590125602498),(22566414702654,22590125602498)⟩,⟨(13410306708370,13424623799928),(13410306708370,13424623799928)⟩,⟨(175952023086573,176077108329208),(176206271271632,176331600358590)⟩⟩
private theorem minor310Cell0Weight14Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (718615411/10000000000 : ℝ)≤minorWeight p (100423/100000 : ℝ) (130023/100000 : ℝ) (130023/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (100423/100000:ℚ))
    (RatInterval.point_contains (130023/100000:ℚ)) (RatInterval.point_contains (130023/100000:ℚ))
  have h0 : (((718615411/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight14Corner1.range
    (RatInterval.point (100423/100000:ℚ)) (RatInterval.point (130023/100000:ℚ))
    (RatInterval.point (130023/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight14Corner2 : MinorBoxPowers := ⟨⟨(22566414702654,22590125602498),(22566414702654,22590125602498)⟩,⟨(10131713317313,10131884385797),(10131713317313,10131884385797)⟩,⟨(22566414702654,22590125602498),(22566414702654,22590125602498)⟩,⟨(13410306708370,13424623799928),(13410306708370,13424623799928)⟩,⟨(175952023086573,176077108329208),(176206271271632,176331600358590)⟩⟩
private theorem minor310Cell0Weight14Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (718615411/10000000000 : ℝ)≤minorWeight p (130023/100000 : ℝ) (100423/100000 : ℝ) (130023/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (130023/100000:ℚ))
    (RatInterval.point_contains (100423/100000:ℚ)) (RatInterval.point_contains (130023/100000:ℚ))
  have h0 : (((718615411/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight14Corner2.range
    (RatInterval.point (130023/100000:ℚ)) (RatInterval.point (100423/100000:ℚ))
    (RatInterval.point (130023/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight14Corner3 : MinorBoxPowers := ⟨⟨(22566414702654,22590125602498),(22566414702654,22590125602498)⟩,⟨(22566414702654,22590125602498),(22566414702654,22590125602498)⟩,⟨(22566414702654,22590125602498),(22566414702654,22590125602498)⟩,⟨(17817402908607,17854864650555),(17817402908607,17854864650555)⟩,⟨(247307549887003,247504241463781),(247743582537622,247940729143566)⟩⟩
private theorem minor310Cell0Weight14Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (718615411/10000000000 : ℝ)≤minorWeight p (130023/100000 : ℝ) (130023/100000 : ℝ) (130023/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (130023/100000:ℚ))
    (RatInterval.point_contains (130023/100000:ℚ)) (RatInterval.point_contains (130023/100000:ℚ))
  have h0 : (((718615411/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight14Corner3.range
    (RatInterval.point (130023/100000:ℚ)) (RatInterval.point (130023/100000:ℚ))
    (RatInterval.point (130023/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight14 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(100423/100000:ℚ), (130023/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(100423/100000:ℚ), (130023/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(100423/100000:ℚ), (130023/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (718615411/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(100423/100000:ℚ), (130023/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight14Corner0Sound p hp) (minor310Cell0Weight14Corner1Sound p hp) (minor310Cell0Weight14Corner2Sound p hp) (minor310Cell0Weight14Corner3Sound p hp)


private def minor310Cell0Weight15Corner0 : MinorBoxPowers := ⟨⟨(4498723921626,4503357158420),(4498723921626,4503357158420)⟩,⟨(8252563174018,8254605949518),(8252563174018,8254605949518)⟩,⟨(11979761785950,11982554301929),(11979761785950,11982554301929)⟩,⟨(7029871732502,7038853711090),(7029871732502,7038853711090)⟩,⟨(45670171321785,45687364934491),(45699505271804,45716717202556)⟩⟩
private theorem minor310Cell0Weight15Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (13874073/100000000 : ℝ)≤minorWeight p (231931/300000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (231931/300000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((13874073/100000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight15Corner0.range
    (RatInterval.point (231931/300000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight15Corner1 : MinorBoxPowers := ⟨⟨(4498723921626,4503357158420),(4498723921626,4503357158420)⟩,⟨(11979761785950,11982554301929),(11979761785950,11982554301929)⟩,⟨(11979761785950,11982554301929),(11979761785950,11982554301929)⟩,⟨(8026975285291,8033369668029),(8026975285291,8033369668029)⟩,⟨(57795968443564,57821101143915),(57830783024880,57855939498498)⟩⟩
private theorem minor310Cell0Weight15Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (13874073/100000000 : ℝ)≤minorWeight p (231931/300000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (231931/300000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((13874073/100000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight15Corner1.range
    (RatInterval.point (231931/300000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight15Corner2 : MinorBoxPowers := ⟨⟨(7783287544371,7785801533724),(7783287544371,7785801533724)⟩,⟨(8252563174018,8254605949518),(8252563174018,8254605949518)⟩,⟨(11979761785950,11982554301929),(11979761785950,11982554301929)⟩,⟨(8543249899162,8548124768022),(8543249899162,8548124768022)⟩,⟨(56296011117565,56320124547536),(56320785485336,56344915670528)⟩⟩
private theorem minor310Cell0Weight15Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (13874073/100000000 : ℝ)≤minorWeight p (276731/300000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (276731/300000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((13874073/100000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight15Corner2.range
    (RatInterval.point (276731/300000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight15Corner3 : MinorBoxPowers := ⟨⟨(7783287544371,7785801533724),(7783287544371,7785801533724)⟩,⟨(11979761785950,11982554301929),(11979761785950,11982554301929)⟩,⟨(11979761785950,11982554301929),(11979761785950,11982554301929)⟩,⟨(9755008114811,9755884842693),(9755008114811,9755884842693)⟩,⟨(69417613310553,69450953114598),(69447325592917,69480687035527)⟩⟩
private theorem minor310Cell0Weight15Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (13874073/100000000 : ℝ)≤minorWeight p (276731/300000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (276731/300000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((13874073/100000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight15Corner3.range
    (RatInterval.point (276731/300000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight15 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(231931/300000:ℚ), (276731/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (13874073/100000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight15Corner0Sound p hp) (minor310Cell0Weight15Corner1Sound p hp) (minor310Cell0Weight15Corner2Sound p hp) (minor310Cell0Weight15Corner3Sound p hp)


private def minor310Cell0Weight16Corner0 : MinorBoxPowers := ⟨⟨(8252563174018,8254605949518),(8252563174018,8254605949518)⟩,⟨(8252563174018,8254605949518),(8252563174018,8254605949518)⟩,⟨(7783287544371,7785801533724),(7783287544371,7785801533724)⟩,⟨(8723008602045,8727327588347),(8723008602045,8727327588347)⟩,⟨(44307373058597,44323720852003),(44327569374340,44343929627467)⟩⟩
private theorem minor310Cell0Weight16Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (818048031/5000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (276731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (276731/300000:ℚ))
  have h0 : (((818048031/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (276731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight16Corner1 : MinorBoxPowers := ⟨⟨(8252563174018,8254605949518),(8252563174018,8254605949518)⟩,⟨(11979761785950,11982554301929),(11979761785950,11982554301929)⟩,⟨(7783287544371,7785801533724),(7783287544371,7785801533724)⟩,⟨(9960263448089,9960407135713),(9960263448089,9960407135713)⟩,⟨(56296011117565,56320124547536),(56320785485336,56344915670528)⟩⟩
private theorem minor310Cell0Weight16Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (818048031/5000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (276731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (276731/300000:ℚ))
  have h0 : (((818048031/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (276731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight16Corner2 : MinorBoxPowers := ⟨⟨(11979761785950,11982554301929),(11979761785950,11982554301929)⟩,⟨(8252563174018,8254605949518),(8252563174018,8254605949518)⟩,⟨(7783287544371,7785801533724),(7783287544371,7785801533724)⟩,⟨(9960263448089,9960407135713),(9960263448089,9960407135713)⟩,⟨(56296011117565,56320124547536),(56320785485336,56344915670528)⟩⟩
private theorem minor310Cell0Weight16Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (818048031/5000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (276731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (276731/300000:ℚ))
  have h0 : (((818048031/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (276731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight16Corner3 : MinorBoxPowers := ⟨⟨(11979761785950,11982554301929),(11979761785950,11982554301929)⟩,⟨(11979761785950,11982554301929),(11979761785950,11982554301929)⟩,⟨(7783287544371,7785801533724),(7783287544371,7785801533724)⟩,⟨(11367707846971,11373008153643),(11367707846971,11373008153643)⟩,⟨(69417613310553,69450953114598),(69447325592917,69480687035527)⟩⟩
private theorem minor310Cell0Weight16Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (818048031/5000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (276731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (276731/300000:ℚ))
  have h0 : (((818048031/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (276731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight16 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(231931/300000:ℚ), (276731/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (818048031/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(231931/300000:ℚ), (276731/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight16Corner0Sound p hp) (minor310Cell0Weight16Corner1Sound p hp) (minor310Cell0Weight16Corner2Sound p hp) (minor310Cell0Weight16Corner3Sound p hp)


private theorem minor310Cell0Weight17First (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(5269/300000:ℚ), (86069/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (86069/300000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (86069/300000 : ℝ)
  have h2 : (⟨(86069/300000:ℚ), (86069/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86069/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(4448053/1250000000000:ℚ), (208424638737/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5269/300000:ℚ) (35584424,36164423)) (right:=powerIntervalFromScaled (86069/300000:ℚ) (207386250352,208424638737)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(70776540803089/10000000000000:ℚ), (2838219342469/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (70776540803089,70955483561725)) (right:=powerIntervalFromScaled (47/25:ℚ) (70776540803089,70955483561725)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(70776576387513/10000000000000:ℚ), (35581954100231/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(9731779253283/1250000000000:ℚ), (78564954653311/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(12961640647/625000000000:ℚ), (208424638737/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86069/300000:ℚ) (207386250352,208424638737)) (right:=powerIntervalFromScaled (86069/300000:ℚ) (207386250352,208424638737)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(850283626443/10000000000000:ℚ), (855374717377/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(76998859308887/10000000000000:ℚ), (19428667756717/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (76998859308887/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell0Weight17Second (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((86069/300000 : ℝ)^p+(47/25 : ℝ)^p) (86069/300000 : ℝ) := by
  let v0 : ℝ := (86069/300000 : ℝ)
  have h0 : (⟨(86069/300000:ℚ), (86069/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86069/300000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(12961640647/625000000000:ℚ), (208424638737/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86069/300000:ℚ) (207386250352,208424638737)) (right:=powerIntervalFromScaled (86069/300000:ℚ) (207386250352,208424638737)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(70776540803089/10000000000000:ℚ), (2838219342469/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (70776540803089,70955483561725)) (right:=powerIntervalFromScaled (47/25:ℚ) (70776540803089,70955483561725)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(70983927053441/10000000000000:ℚ), (35581954100231/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(15616463951757/2000000000000:ℚ), (78564954653311/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(850283626443/10000000000000:ℚ), (855374717377/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(75416938517/9765625000:ℚ), (19428667756717/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (75416938517/9765625000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell0Weight17Data : MinorBoxPowers := ⟨⟨(207386250352,208424638737),(207386250352,208424638737)⟩,⟨(207386250352,208424638737),(207386250352,208424638737)⟩,⟨(70776540803089,70955483561725),(70776540803089,70955483561725)⟩,⟨(634830683164,641203826254),(634830683164,641203826254)⟩,⟨(269077606705534,269297243055131),(270226266493347,270447125943648)⟩⟩

private theorem minor310Cell0Weight17 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(5269/300000:ℚ), (86069/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(5269/300000:ℚ), (86069/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(23829699/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(5269/300000:ℚ), (86069/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(5269/300000:ℚ), (86069/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell0Weight17First p hp y hy)
  have boundY : minorWeight p (86069/300000 : ℝ) y (47/25 : ℝ)≤minorWeight p (86069/300000 : ℝ) (86069/300000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (86069/300000 : ℝ) y,minorWeight_swap p (86069/300000 : ℝ) (86069/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(86069/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell0Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell0Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (86069/300000:ℚ)) (RatInterval.point_contains (86069/300000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell0Weight17Data.range (RatInterval.point (86069/300000:ℚ)) (RatInterval.point (86069/300000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((23829699/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell0Weight18First (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(5269/300000 : ℝ)^p) (86069/300000 : ℝ) := by
  let v0 : ℝ := (5269/300000 : ℝ)
  have h0 : (⟨(5269/300000:ℚ), (5269/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5269/300000:ℚ)
  let v2 : ℝ := (86069/300000 : ℝ)
  have h2 : (⟨(86069/300000:ℚ), (86069/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86069/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(70776540803089/10000000000000:ℚ), (51512961298773/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (70776540803089,70955483561725)) (right:=powerIntervalFromScaled (53/25:ℚ) (102716726157511,103025922597546)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(4448053/1250000000000:ℚ), (36164423/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5269/300000:ℚ) (35584424,36164423)) (right:=powerIntervalFromScaled (5269/300000:ℚ) (35584424,36164423)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(70776576387513/10000000000000:ℚ), (103025958761969/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(9731779253283/1250000000000:ℚ), (56870329236607/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(12961640647/625000000000:ℚ), (208424638737/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86069/300000:ℚ) (207386250352,208424638737)) (right:=powerIntervalFromScaled (86069/300000:ℚ) (207386250352,208424638737)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(850283626443/10000000000000:ℚ), (855374717377/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(76998859308887/10000000000000:ℚ), (112890374846771/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (76998859308887/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell0Weight18Second (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((86069/300000 : ℝ)^p+(5269/300000 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (86069/300000 : ℝ)
  have h0 : (⟨(86069/300000:ℚ), (86069/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86069/300000:ℚ)
  let v2 : ℝ := (5269/300000 : ℝ)
  have h2 : (⟨(5269/300000:ℚ), (5269/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5269/300000:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(12961640647/625000000000:ℚ), (208424638737/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86069/300000:ℚ) (207386250352,208424638737)) (right:=powerIntervalFromScaled (86069/300000:ℚ) (207386250352,208424638737)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(4448053/1250000000000:ℚ), (36164423/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5269/300000:ℚ) (35584424,36164423)) (right:=powerIntervalFromScaled (5269/300000:ℚ) (35584424,36164423)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(25927729347/1250000000000:ℚ), (5211520079/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(228164018253/10000000000000:ℚ), (230140726689/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(70776540803089/10000000000000:ℚ), (2838219342469/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (70776540803089,70955483561725)) (right:=powerIntervalFromScaled (47/25:ℚ) (70776540803089,70955483561725)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(36272977161583/1250000000000:ℚ), (7280032613433/250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-290973140519067/10000000000000:ℚ), (-11598147062639/400000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-11598147062639/400000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell0Weight18Data : MinorBoxPowers := ⟨⟨(207386250352,208424638737),(207386250352,208424638737)⟩,⟨(70776540803089,70955483561725),(70776540803089,70955483561725)⟩,⟨(35584424,36164423),(35584424,36164423)⟩,⟨(5058237537946,5070744016011),(5058237537946,5070744016011)⟩,⟨(267764291871812,267982531285743),(268904109052557,269123560766300)⟩⟩

private theorem minor310Cell0Weight18 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(5269/300000:ℚ), (86069/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(5269/300000:ℚ), (86069/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(5269/300000 : ℝ)^p) : minorWeight p x y z≤(94686711/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(5269/300000:ℚ), (86069/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(5269/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell0Weight18First p hp y hy)
  have boundY : minorWeight p (86069/300000 : ℝ) y (5269/300000 : ℝ)≤minorWeight p (86069/300000 : ℝ) (47/25 : ℝ) (5269/300000 : ℝ) := by
    rw [minorWeight_swap p (86069/300000 : ℝ) y,minorWeight_swap p (86069/300000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(86069/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell0Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell0Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (86069/300000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (5269/300000:ℚ))
  have exactUpper : ((minor310Cell0Weight18Data.range (RatInterval.point (86069/300000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (5269/300000:ℚ))).hi:ℝ)≤
      (((94686711/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell0Weight19Corner0 : MinorBoxPowers := ⟨⟨(8740654311167,8742170541167),(8740654311167,8742170541167)⟩,⟨(8740654311167,8742170541167),(8740654311167,8742170541167)⟩,⟨(25173074560537,25203078914475),(25173074560537,25203078914475)⟩,⟨(9086944120071,9090096994398),(9086944120071,9090096994398)⟩,⟨(113949715796232,114018446685840),(114097798145335,114166655097203)⟩⟩
private theorem minor310Cell0Weight19Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (10098381/156250000 : ℝ)≤minorWeight p (287269/300000 : ℝ) (287269/300000 : ℝ) (404069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (287269/300000:ℚ))
    (RatInterval.point_contains (287269/300000:ℚ)) (RatInterval.point_contains (404069/300000:ℚ))
  have h0 : (((10098381/156250000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight19Corner0.range
    (RatInterval.point (287269/300000:ℚ)) (RatInterval.point (287269/300000:ℚ))
    (RatInterval.point (404069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight19Corner1 : MinorBoxPowers := ⟨⟨(8740654311167,8742170541167),(8740654311167,8742170541167)⟩,⟨(25173074560537,25203078914475),(25173074560537,25203078914475)⟩,⟨(25173074560537,25203078914475),(25173074560537,25203078914475)⟩,⟨(13229759964235,13243231526551),(13229759964235,13243231526551)⟩,⟨(196839878916722,196985289596858),(197183807723398,197329557842200)⟩⟩
private theorem minor310Cell0Weight19Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (10098381/156250000 : ℝ)≤minorWeight p (287269/300000 : ℝ) (404069/300000 : ℝ) (404069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (287269/300000:ℚ))
    (RatInterval.point_contains (404069/300000:ℚ)) (RatInterval.point_contains (404069/300000:ℚ))
  have h0 : (((10098381/156250000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight19Corner1.range
    (RatInterval.point (287269/300000:ℚ)) (RatInterval.point (404069/300000:ℚ))
    (RatInterval.point (404069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight19Corner2 : MinorBoxPowers := ⟨⟨(25173074560537,25203078914475),(25173074560537,25203078914475)⟩,⟨(8740654311167,8742170541167),(8740654311167,8742170541167)⟩,⟨(25173074560537,25203078914475),(25173074560537,25203078914475)⟩,⟨(13229759964235,13243231526551),(13229759964235,13243231526551)⟩,⟨(196839878916722,196985289596858),(197183807723398,197329557842200)⟩⟩
private theorem minor310Cell0Weight19Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (10098381/156250000 : ℝ)≤minorWeight p (404069/300000 : ℝ) (287269/300000 : ℝ) (404069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (404069/300000:ℚ))
    (RatInterval.point_contains (287269/300000:ℚ)) (RatInterval.point_contains (404069/300000:ℚ))
  have h0 : (((10098381/156250000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight19Corner2.range
    (RatInterval.point (404069/300000:ℚ)) (RatInterval.point (287269/300000:ℚ))
    (RatInterval.point (404069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight19Corner3 : MinorBoxPowers := ⟨⟨(25173074560537,25203078914475),(25173074560537,25203078914475)⟩,⟨(25173074560537,25203078914475),(25173074560537,25203078914475)⟩,⟨(25173074560537,25203078914475),(25173074560537,25203078914475)⟩,⟨(19254640387138,19300567819980),(19254640387138,19300567819980)⟩,⟨(297078124490206,297327910682561),(297672328549876,297922761881127)⟩⟩
private theorem minor310Cell0Weight19Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (10098381/156250000 : ℝ)≤minorWeight p (404069/300000 : ℝ) (404069/300000 : ℝ) (404069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (404069/300000:ℚ))
    (RatInterval.point_contains (404069/300000:ℚ)) (RatInterval.point_contains (404069/300000:ℚ))
  have h0 : (((10098381/156250000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight19Corner3.range
    (RatInterval.point (404069/300000:ℚ)) (RatInterval.point (404069/300000:ℚ))
    (RatInterval.point (404069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight19 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(287269/300000:ℚ), (404069/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(287269/300000:ℚ), (404069/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(287269/300000:ℚ), (404069/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (10098381/156250000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(287269/300000:ℚ), (404069/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight19Corner0Sound p hp) (minor310Cell0Weight19Corner1Sound p hp) (minor310Cell0Weight19Corner2Sound p hp) (minor310Cell0Weight19Corner3Sound p hp)


private def minor310Cell0Weight20Corner0 : MinorBoxPowers := ⟨⟨(4204458441241,4209155533735),(4204458441241,4209155533735)⟩,⟨(7850619675806,7853068243223),(7850619675806,7853068243223)⟩,⟨(12513138144381,12516758501728),(12513138144381,12516758501728)⟩,⟨(6741947908636,6751584934442),(6741947908636,6751584934442)⟩,⟨(45166899203499,45183779270269),(45200104535296,45217005246797)⟩⟩
private theorem minor310Cell0Weight20Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (10273777/78125000 : ℝ)≤minorWeight p (226931/300000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (226931/300000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((10273777/78125000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight20Corner0.range
    (RatInterval.point (226931/300000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight20Corner1 : MinorBoxPowers := ⟨⟨(4204458441241,4209155533735),(4204458441241,4209155533735)⟩,⟨(12513138144381,12516758501728),(12513138144381,12516758501728)⟩,⟨(12513138144381,12516758501728),(12513138144381,12516758501728)⟩,⟨(7958658396931,7965245026418),(7958658396931,7965245026418)⟩,⟨(60451708880560,60478669769690),(60493127453282,60520117087117)⟩⟩
private theorem minor310Cell0Weight20Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (10273777/78125000 : ℝ)≤minorWeight p (226931/300000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (226931/300000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((10273777/78125000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight20Corner1.range
    (RatInterval.point (226931/300000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight20Corner2 : MinorBoxPowers := ⟨⟨(8228152607415,8230220758694),(8228152607415,8230220758694)⟩,⟨(7850619675806,7853068243223),(7850619675806,7853068243223)⟩,⟨(12513138144381,12516758501728),(12513138144381,12516758501728)⟩,⟨(8560439193801,8565261493042),(8560439193801,8565261493042)⟩,⟨(58252039000391,58277483541253),(58279850207660,58305313793289)⟩⟩
private theorem minor310Cell0Weight20Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (10273777/78125000 : ℝ)≤minorWeight p (281731/300000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (281731/300000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((10273777/78125000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight20Corner2.range
    (RatInterval.point (281731/300000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight20Corner3 : MinorBoxPowers := ⟨⟨(8228152607415,8230220758694),(8228152607415,8230220758694)⟩,⟨(12513138144381,12516758501728),(12513138144381,12516758501728)⟩,⟨(12513138144381,12516758501728),(12513138144381,12516758501728)⟩,⟨(10104946789512,10105330417031),(10104946789512,10105330417031)⟩,⟨(75051683968331,75089181825576),(75086928403012,75124452609995)⟩⟩
private theorem minor310Cell0Weight20Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (10273777/78125000 : ℝ)≤minorWeight p (281731/300000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (281731/300000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((10273777/78125000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight20Corner3.range
    (RatInterval.point (281731/300000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight20 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(226931/300000:ℚ), (281731/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (10273777/78125000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight20Corner0Sound p hp) (minor310Cell0Weight20Corner1Sound p hp) (minor310Cell0Weight20Corner2Sound p hp) (minor310Cell0Weight20Corner3Sound p hp)


private def minor310Cell0Weight21Corner0 : MinorBoxPowers := ⟨⟨(7850619675806,7853068243223),(7850619675806,7853068243223)⟩,⟨(7850619675806,7853068243223),(7850619675806,7853068243223)⟩,⟨(8228152607415,8230220758694),(8228152607415,8230220758694)⟩,⟨(8418620758465,8423873025408),(8418620758465,8423873025408)⟩,⟨(43214282471095,43229959336839),(43235384249945,43251074003392)⟩⟩
private theorem minor310Cell0Weight21Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1560692347/10000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (281731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (281731/300000:ℚ))
  have h0 : (((1560692347/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (281731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight21Corner1 : MinorBoxPowers := ⟨⟨(7850619675806,7853068243223),(7850619675806,7853068243223)⟩,⟨(12513138144381,12516758501728),(12513138144381,12516758501728)⟩,⟨(8228152607415,8230220758694),(8228152607415,8230220758694)⟩,⟨(9937918194846,9938142431790),(9937918194846,9938142431790)⟩,⟨(58252039000391,58277483541253),(58279850207660,58305313793289)⟩⟩
private theorem minor310Cell0Weight21Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1560692347/10000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (281731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (281731/300000:ℚ))
  have h0 : (((1560692347/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (281731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight21Corner2 : MinorBoxPowers := ⟨⟨(12513138144381,12516758501728),(12513138144381,12516758501728)⟩,⟨(7850619675806,7853068243223),(7850619675806,7853068243223)⟩,⟨(8228152607415,8230220758694),(8228152607415,8230220758694)⟩,⟨(9937918194846,9938142431790),(9937918194846,9938142431790)⟩,⟨(58252039000391,58277483541253),(58279850207660,58305313793289)⟩⟩
private theorem minor310Cell0Weight21Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1560692347/10000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (281731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (281731/300000:ℚ))
  have h0 : (((1560692347/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (281731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight21Corner3 : MinorBoxPowers := ⟨⟨(12513138144381,12516758501728),(12513138144381,12516758501728)⟩,⟨(12513138144381,12516758501728),(12513138144381,12516758501728)⟩,⟨(8228152607415,8230220758694),(8228152607415,8230220758694)⟩,⟨(11724615826547,11731401245052),(11724615826547,11731401245052)⟩,⟨(75051683968331,75089181825576),(75086928403012,75124452609995)⟩⟩
private theorem minor310Cell0Weight21Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1560692347/10000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (281731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (281731/300000:ℚ))
  have h0 : (((1560692347/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (281731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight21 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(226931/300000:ℚ), (281731/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1560692347/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(226931/300000:ℚ), (281731/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight21Corner0Sound p hp) (minor310Cell0Weight21Corner1Sound p hp) (minor310Cell0Weight21Corner2Sound p hp) (minor310Cell0Weight21Corner3Sound p hp)


private theorem minor310Cell0Weight22First (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (95569/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (95569/300000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (95569/300000 : ℝ)
  have h2 : (⟨(95569/300000:ℚ), (95569/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (95569/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (144170679071/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (95569/300000:ℚ) (287024998189,288341358142)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(67333681140569/10000000000000:ℚ), (67499576023819/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (67333681140569,67499576023819)) (right:=powerIntervalFromScaled (37/20:ℚ) (67333681140569,67499576023819)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(67333681140569/10000000000000:ℚ), (67787917381961/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(592536394037/80000000000:ℚ), (14967572157937/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(287024998189/10000000000000:ℚ), (144170679071/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (95569/300000:ℚ) (287024998189,288341358142)) (right:=powerIntervalFromScaled (95569/300000:ℚ) (287024998189,288341358142)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(588401246287/5000000000000:ℚ), (236670586763/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(7288369632081/1000000000000:ℚ), (73661058297111/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (7288369632081/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell0Weight22Second (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((95569/300000 : ℝ)^p+(37/20 : ℝ)^p) (95569/300000 : ℝ) := by
  let v0 : ℝ := (95569/300000 : ℝ)
  have h0 : (⟨(95569/300000:ℚ), (95569/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (95569/300000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(287024998189/10000000000000:ℚ), (144170679071/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (95569/300000:ℚ) (287024998189,288341358142)) (right:=powerIntervalFromScaled (95569/300000:ℚ) (287024998189,288341358142)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(67333681140569/10000000000000:ℚ), (67499576023819/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (67333681140569,67499576023819)) (right:=powerIntervalFromScaled (37/20:ℚ) (67333681140569,67499576023819)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(33810353069379/5000000000000:ℚ), (67787917381961/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(74382776752633/10000000000000:ℚ), (14967572157937/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(588401246287/5000000000000:ℚ), (236670586763/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(36599711909409/5000000000000:ℚ), (73661058297111/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (36599711909409/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell0Weight22Data : MinorBoxPowers := ⟨⟨(287024998189,288341358142),(287024998189,288341358142)⟩,⟨(287024998189,288341358142),(287024998189,288341358142)⟩,⟨(67333681140569,67499576023819),(67333681140569,67499576023819)⟩,⟨(799937944470,807292153606),(799937944470,807292153606)⟩,⟨(248586421269137,248784447972913),(249622125343171,249821234506627)⟩⟩

private theorem minor310Cell0Weight22 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (95569/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (95569/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(2029707/625000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (95569/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (95569/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell0Weight22First p hp y hy)
  have boundY : minorWeight p (95569/300000 : ℝ) y (37/20 : ℝ)≤minorWeight p (95569/300000 : ℝ) (95569/300000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (95569/300000 : ℝ) y,minorWeight_swap p (95569/300000 : ℝ) (95569/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(95569/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell0Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell0Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (95569/300000:ℚ)) (RatInterval.point_contains (95569/300000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell0Weight22Data.range (RatInterval.point (95569/300000:ℚ)) (RatInterval.point (95569/300000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((2029707/625000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell0Weight23First (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (95569/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (95569/300000 : ℝ)
  have h2 : (⟨(95569/300000:ℚ), (95569/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (95569/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(67333681140569/10000000000000:ℚ), (53809503386251/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (67333681140569,67499576023819)) (right:=powerIntervalFromScaled (43/20:ℚ) (107289995169595,107619006772502)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(67333681140569/10000000000000:ℚ), (13452375846563/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(592536394037/80000000000:ℚ), (23762276695369/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(287024998189/10000000000000:ℚ), (144170679071/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (95569/300000:ℚ) (287024998189,288341358142)) (right:=powerIntervalFromScaled (95569/300000:ℚ) (287024998189,288341358142)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(588401246287/5000000000000:ℚ), (236670586763/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(7288369632081/1000000000000:ℚ), (117634580984271/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (7288369632081/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell0Weight23Second (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((95569/300000 : ℝ)^p+(0 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (95569/300000 : ℝ)
  have h0 : (⟨(95569/300000:ℚ), (95569/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (95569/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(287024998189/10000000000000:ℚ), (144170679071/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (95569/300000:ℚ) (287024998189,288341358142)) (right:=powerIntervalFromScaled (95569/300000:ℚ) (287024998189,288341358142)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(287024998189/10000000000000:ℚ), (4505333721/156250000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(315727498007/10000000000000:ℚ), (318328859391/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(67333681140569/10000000000000:ℚ), (67499576023819/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (67333681140569,67499576023819)) (right:=powerIntervalFromScaled (37/20:ℚ) (67333681140569,67499576023819)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(69017023169083/2500000000000:ℚ), (138509130000877/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-276702532503747/10000000000000:ℚ), (-275749763816941/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-275749763816941/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell0Weight23Data : MinorBoxPowers := ⟨⟨(287024998189,288341358142),(287024998189,288341358142)⟩,⟨(67333681140569,67499576023819),(67333681140569,67499576023819)⟩,⟨(0,2),(0,2)⟩,⟨(5578092824159,5589902938108),(5578092824159,5589902938108)⟩,⟨(246826484437208,247022674211379),(247851151268782,248048410159165)⟩⟩

private theorem minor310Cell0Weight23 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (95569/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (95569/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(113235477/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (95569/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell0Weight23First p hp y hy)
  have boundY : minorWeight p (95569/300000 : ℝ) y (0 : ℝ)≤minorWeight p (95569/300000 : ℝ) (37/20 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (95569/300000 : ℝ) y,minorWeight_swap p (95569/300000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(95569/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell0Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell0Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (95569/300000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell0Weight23Data.range (RatInterval.point (95569/300000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((113235477/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell0Weight24Corner0 : MinorBoxPowers := ⟨⟨(7485005541341,7487800239965),(7485005541341,7487800239965)⟩,⟨(7485005541341,7487800239965),(7485005541341,7487800239965)⟩,⟨(27976462807513,28013624992848),(27976462807513,28013624992848)⟩,⟨(8137814783765,8143892798110),(8137814783765,8143892798110)⟩,⟨(115261657031049,115331506428803),(115454186664776,115524200518193)⟩⟩
private theorem minor310Cell0Weight24Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (583359249/10000000000 : ℝ)≤minorWeight p (273269/300000 : ℝ) (273269/300000 : ℝ) (418069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (273269/300000:ℚ))
    (RatInterval.point_contains (273269/300000:ℚ)) (RatInterval.point_contains (418069/300000:ℚ))
  have h0 : (((583359249/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight24Corner0.range
    (RatInterval.point (273269/300000:ℚ)) (RatInterval.point (273269/300000:ℚ))
    (RatInterval.point (418069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight24Corner1 : MinorBoxPowers := ⟨⟨(7485005541341,7487800239965),(7485005541341,7487800239965)⟩,⟨(27976462807513,28013624992848),(27976462807513,28013624992848)⟩,⟨(27976462807513,28013624992848),(27976462807513,28013624992848)⟩,⟨(13000360818255,13012771068598),(13000360818255,13012771068598)⟩,⟨(221756194852372,221926566817944),(222208580629555,222379412466750)⟩⟩
private theorem minor310Cell0Weight24Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (583359249/10000000000 : ℝ)≤minorWeight p (273269/300000 : ℝ) (418069/300000 : ℝ) (418069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (273269/300000:ℚ))
    (RatInterval.point_contains (418069/300000:ℚ)) (RatInterval.point_contains (418069/300000:ℚ))
  have h0 : (((583359249/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight24Corner1.range
    (RatInterval.point (273269/300000:ℚ)) (RatInterval.point (418069/300000:ℚ))
    (RatInterval.point (418069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight24Corner2 : MinorBoxPowers := ⟨⟨(27976462807513,28013624992848),(27976462807513,28013624992848)⟩,⟨(7485005541341,7487800239965),(7485005541341,7487800239965)⟩,⟨(27976462807513,28013624992848),(27976462807513,28013624992848)⟩,⟨(13000360818255,13012771068598),(13000360818255,13012771068598)⟩,⟨(221756194852372,221926566817944),(222208580629555,222379412466750)⟩⟩
private theorem minor310Cell0Weight24Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (583359249/10000000000 : ℝ)≤minorWeight p (418069/300000 : ℝ) (273269/300000 : ℝ) (418069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (418069/300000:ℚ))
    (RatInterval.point_contains (273269/300000:ℚ)) (RatInterval.point_contains (418069/300000:ℚ))
  have h0 : (((583359249/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight24Corner2.range
    (RatInterval.point (418069/300000:ℚ)) (RatInterval.point (273269/300000:ℚ))
    (RatInterval.point (418069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight24Corner3 : MinorBoxPowers := ⟨⟨(27976462807513,28013624992848),(27976462807513,28013624992848)⟩,⟨(27976462807513,28013624992848),(27976462807513,28013624992848)⟩,⟨(27976462807513,28013624992848),(27976462807513,28013624992848)⟩,⟨(20752898594651,20808068920605),(20752898594651,20808068920605)⟩,⟨(354642944345607,354956711313722),(355433507812623,355748170532824)⟩⟩
private theorem minor310Cell0Weight24Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (583359249/10000000000 : ℝ)≤minorWeight p (418069/300000 : ℝ) (418069/300000 : ℝ) (418069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (418069/300000:ℚ))
    (RatInterval.point_contains (418069/300000:ℚ)) (RatInterval.point_contains (418069/300000:ℚ))
  have h0 : (((583359249/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight24Corner3.range
    (RatInterval.point (418069/300000:ℚ)) (RatInterval.point (418069/300000:ℚ))
    (RatInterval.point (418069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight24 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(273269/300000:ℚ), (418069/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(273269/300000:ℚ), (418069/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(273269/300000:ℚ), (418069/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (583359249/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(273269/300000:ℚ), (418069/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight24Corner0Sound p hp) (minor310Cell0Weight24Corner1Sound p hp) (minor310Cell0Weight24Corner2Sound p hp) (minor310Cell0Weight24Corner3Sound p hp)


private def minor310Cell0Weight25Corner0 : MinorBoxPowers := ⟨⟨(3923523014105,3928256316617),(3923523014105,3928256316617)⟩,⟨(7462158711833,7464974287914),(7462158711833,7464974287914)⟩,⟨(13062374882960,13066878400624),(13062374882960,13066878400624)⟩,⟨(6460475306548,6470709733005),(6460475306548,6470709733005)⟩,⟨(44796963248450,44813613725562),(44834013553753,44850686990993)⟩⟩
private theorem minor310Cell0Weight25Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1243844731/10000000000 : ℝ)≤minorWeight p (73977/100000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (73977/100000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1243844731/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight25Corner0.range
    (RatInterval.point (73977/100000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight25Corner1 : MinorBoxPowers := ⟨⟨(3923523014105,3928256316617),(3923523014105,3928256316617)⟩,⟨(13062374882960,13066878400624),(13062374882960,13066878400624)⟩,⟨(13062374882960,13066878400624),(13062374882960,13066878400624)⟩,⟨(7884998725187,7891790261854),(7884998725187,7891790261854)⟩,⟨(63314575506526,63343539548780),(63363148011763,63392146321440)⟩⟩
private theorem minor310Cell0Weight25Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1243844731/10000000000 : ℝ)≤minorWeight p (73977/100000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (73977/100000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1243844731/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight25Corner1.range
    (RatInterval.point (73977/100000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight25Corner2 : MinorBoxPowers := ⟨⟨(8689943183040,8691515787248),(8689943183040,8691515787248)⟩,⟨(7462158711833,7464974287914),(7462158711833,7464974287914)⟩,⟨(13062374882960,13066878400624),(13062374882960,13066878400624)⟩,⟨(8572191111514,8576977398368),(8572191111514,8576977398368)⟩,⟨(60395319864926,60422241631102),(60426157161088,60453100320703)⟩⟩
private theorem minor310Cell0Weight25Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1243844731/10000000000 : ℝ)≤minorWeight p (95577/100000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (95577/100000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1243844731/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight25Corner2.range
    (RatInterval.point (95577/100000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight25Corner3 : MinorBoxPowers := ⟨⟨(8689943183040,8691515787248),(8689943183040,8691515787248)⟩,⟨(13062374882960,13066878400624),(13062374882960,13066878400624)⟩,⟨(13062374882960,13066878400624),(13062374882960,13066878400624)⟩,⟨(10460630981995,10462344143296),(10460630981995,10462344143296)⟩,⟨(81051866299086,81093907672805),(81093186047483,81135259101388)⟩⟩
private theorem minor310Cell0Weight25Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1243844731/10000000000 : ℝ)≤minorWeight p (95577/100000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (95577/100000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1243844731/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight25Corner3.range
    (RatInterval.point (95577/100000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight25 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(73977/100000:ℚ), (95577/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1243844731/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight25Corner0Sound p hp) (minor310Cell0Weight25Corner1Sound p hp) (minor310Cell0Weight25Corner2Sound p hp) (minor310Cell0Weight25Corner3Sound p hp)


private def minor310Cell0Weight26Corner0 : MinorBoxPowers := ⟨⟨(7462158711833,7464974287914),(7462158711833,7464974287914)⟩,⟨(7462158711833,7464974287914),(7462158711833,7464974287914)⟩,⟨(8689943183040,8691515787248),(8689943183040,8691515787248)⟩,⟨(8120137704576,8126266541982),(8120137704576,8126266541982)⟩,⟨(42263930200626,42279029316126),(42285559430955,42300671637090)⟩⟩
private theorem minor310Cell0Weight26Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (744901197/5000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (95577/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (95577/100000:ℚ))
  have h0 : (((744901197/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (95577/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight26Corner1 : MinorBoxPowers := ⟨⟨(7462158711833,7464974287914),(7462158711833,7464974287914)⟩,⟨(13062374882960,13066878400624),(13062374882960,13066878400624)⟩,⟨(8689943183040,8691515787248),(8689943183040,8691515787248)⟩,⟨(9910613756859,9910936173528),(9910613756859,9910936173528)⟩,⟨(60395319864926,60422241631102),(60426157161088,60453100320703)⟩⟩
private theorem minor310Cell0Weight26Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (744901197/5000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (95577/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (95577/100000:ℚ))
  have h0 : (((744901197/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (95577/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight26Corner2 : MinorBoxPowers := ⟨⟨(13062374882960,13066878400624),(13062374882960,13066878400624)⟩,⟨(7462158711833,7464974287914),(7462158711833,7464974287914)⟩,⟨(8689943183040,8691515787248),(8689943183040,8691515787248)⟩,⟨(9910613756859,9910936173528),(9910613756859,9910936173528)⟩,⟨(60395319864926,60422241631102),(60426157161088,60453100320703)⟩⟩
private theorem minor310Cell0Weight26Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (744901197/5000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (95577/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (95577/100000:ℚ))
  have h0 : (((744901197/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (95577/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight26Corner3 : MinorBoxPowers := ⟨⟨(13062374882960,13066878400624),(13062374882960,13066878400624)⟩,⟨(13062374882960,13066878400624),(13062374882960,13066878400624)⟩,⟨(8689943183040,8691515787248),(8689943183040,8691515787248)⟩,⟨(12087550331788,12095886622996),(12087550331788,12095886622996)⟩,⟨(81051866299086,81093907672805),(81093186047483,81135259101388)⟩⟩
private theorem minor310Cell0Weight26Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (744901197/5000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (95577/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (95577/100000:ℚ))
  have h0 : (((744901197/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (95577/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight26 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(73977/100000:ℚ), (95577/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (744901197/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(73977/100000:ℚ), (95577/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight26Corner0Sound p hp) (minor310Cell0Weight26Corner1Sound p hp) (minor310Cell0Weight26Corner2Sound p hp) (minor310Cell0Weight26Corner3Sound p hp)


private theorem minor310Cell0Weight27First (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (35023/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (35023/100000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (35023/100000 : ℝ)
  have h2 : (⟨(35023/100000:ℚ), (35023/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35023/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (193403964017/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (35023/100000:ℚ) (385188027829,386807928034)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(32003045361199/5000000000000:ℚ), (32079795613041/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64006090722398,64159591226082)) (right:=powerIntervalFromScaled (91/50:ℚ) (64006090722398,64159591226082)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(32003045361199/5000000000000:ℚ), (16136599788529/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(70406699794637/10000000000000:ℚ), (14251844933229/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(385188027829/10000000000000:ℚ), (193403964017/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35023/100000:ℚ) (385188027829,386807928034)) (right:=powerIntervalFromScaled (35023/100000:ℚ) (385188027829,386807928034)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(789635457049/5000000000000:ℚ), (396864934163/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(13763848011597/2000000000000:ℚ), (69679953752047/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (13763848011597/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell0Weight27Second (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((35023/100000 : ℝ)^p+(91/50 : ℝ)^p) (35023/100000 : ℝ) := by
  let v0 : ℝ := (35023/100000 : ℝ)
  have h0 : (⟨(35023/100000:ℚ), (35023/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35023/100000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(385188027829/10000000000000:ℚ), (193403964017/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35023/100000:ℚ) (385188027829,386807928034)) (right:=powerIntervalFromScaled (35023/100000:ℚ) (385188027829,386807928034)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(32003045361199/5000000000000:ℚ), (32079795613041/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64006090722398,64159591226082)) (right:=powerIntervalFromScaled (91/50:ℚ) (64006090722398,64159591226082)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(64391278750227/10000000000000:ℚ), (16136599788529/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(70830406625249/10000000000000:ℚ), (14251844933229/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(789635457049/5000000000000:ℚ), (396864934163/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(69242946888597/10000000000000:ℚ), (69679953752047/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (69242946888597/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell0Weight27Data : MinorBoxPowers := ⟨⟨(385188027829,386807928034),(385188027829,386807928034)⟩,⟨(385188027829,386807928034),(385188027829,386807928034)⟩,⟨(64006090722398,64159591226082),(64006090722398,64159591226082)⟩,⟨(986125487694,994437188628),(986125487694,994437188628)⟩,⟨(229660872137060,229839312125024),(230593799410011,230773196102369)⟩⟩

private theorem minor310Cell0Weight27 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (35023/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (35023/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(8660049/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (35023/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (35023/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell0Weight27First p hp y hy)
  have boundY : minorWeight p (35023/100000 : ℝ) y (91/50 : ℝ)≤minorWeight p (35023/100000 : ℝ) (35023/100000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (35023/100000 : ℝ) y,minorWeight_swap p (35023/100000 : ℝ) (35023/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(35023/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell0Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell0Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (35023/100000:ℚ)) (RatInterval.point_contains (35023/100000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell0Weight27Data.range (RatInterval.point (35023/100000:ℚ)) (RatInterval.point (35023/100000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((8660049/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell0Weight28First (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (35023/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (35023/100000 : ℝ)
  have h2 : (⟨(35023/100000:ℚ), (35023/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35023/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(32003045361199/5000000000000:ℚ), (112348934022979/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64006090722398,64159591226082)) (right:=powerIntervalFromScaled (109/50:ℚ) (111999254058071,112348934022979)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(32003045361199/5000000000000:ℚ), (112348934022981/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(70406699794637/10000000000000:ℚ), (31008305790343/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(385188027829/10000000000000:ℚ), (193403964017/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35023/100000:ℚ) (385188027829,386807928034)) (right:=powerIntervalFromScaled (35023/100000:ℚ) (385188027829,386807928034)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(789635457049/5000000000000:ℚ), (396864934163/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(13763848011597/2000000000000:ℚ), (61226976123637/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (13763848011597/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell0Weight28Second (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((35023/100000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (35023/100000 : ℝ)
  have h0 : (⟨(35023/100000:ℚ), (35023/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35023/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(385188027829/10000000000000:ℚ), (193403964017/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35023/100000:ℚ) (385188027829,386807928034)) (right:=powerIntervalFromScaled (35023/100000:ℚ) (385188027829,386807928034)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(385188027829/10000000000000:ℚ), (96701982009/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(423706830611/10000000000000:ℚ), (53379494069/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(32003045361199/5000000000000:ℚ), (32079795613041/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64006090722398,64159591226082)) (right:=powerIntervalFromScaled (91/50:ℚ) (64006090722398,64159591226082)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(262424971961831/10000000000000:ℚ), (263310962391841/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-26288725556123/1000000000000:ℚ), (-261997936009279/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-261997936009279/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell0Weight28Data : MinorBoxPowers := ⟨⟨(385188027829,386807928034),(385188027829,386807928034)⟩,⟨(64006090722398,64159591226082),(64006090722398,64159591226082)⟩,⟨(0,2),(0,2)⟩,⟨(6082539028599,6093505470129),(6082539028599,6093505470129)⟩,⟨(227374704758034,227550804294600),(228294264196141,228471304444338)⟩⟩

private theorem minor310Cell0Weight28 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (35023/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (35023/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(33499249/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (35023/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell0Weight28First p hp y hy)
  have boundY : minorWeight p (35023/100000 : ℝ) y (0 : ℝ)≤minorWeight p (35023/100000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (35023/100000 : ℝ) y,minorWeight_swap p (35023/100000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(35023/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell0Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell0Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (35023/100000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell0Weight28Data.range (RatInterval.point (35023/100000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((33499249/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell0Weight29Corner0 : MinorBoxPowers := ⟨⟨(6357662432520,6361374263032),(6357662432520,6361374263032)⟩,⟨(6357662432520,6361374263032),(6357662432520,6361374263032)⟩,⟨(30984089923594,31029335260718),(30984089923594,31029335260718)⟩,⟨(7245653777038,7254116789998),(7245653777038,7254116789998)⟩,⟨(118671437479099,118744211137651),(118911455871724,118984436296120)⟩⟩
private theorem minor310Cell0Weight29Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (504972123/10000000000 : ℝ)≤minorWeight p (86423/100000 : ℝ) (86423/100000 : ℝ) (144023/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (86423/100000:ℚ))
    (RatInterval.point_contains (86423/100000:ℚ)) (RatInterval.point_contains (144023/100000:ℚ))
  have h0 : (((504972123/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight29Corner0.range
    (RatInterval.point (86423/100000:ℚ)) (RatInterval.point (86423/100000:ℚ))
    (RatInterval.point (144023/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight29Corner1 : MinorBoxPowers := ⟨⟨(6357662432520,6361374263032),(6357662432520,6361374263032)⟩,⟨(30984089923594,31029335260718),(30984089923594,31029335260718)⟩,⟨(30984089923594,31029335260718),(30984089923594,31029335260718)⟩,⟨(12722349147467,12733493026194),(12722349147467,12733493026194)⟩,⟨(251159160287436,251359877837079),(251740287029570,251941613291331)⟩⟩
private theorem minor310Cell0Weight29Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (504972123/10000000000 : ℝ)≤minorWeight p (86423/100000 : ℝ) (144023/100000 : ℝ) (144023/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (86423/100000:ℚ))
    (RatInterval.point_contains (144023/100000:ℚ)) (RatInterval.point_contains (144023/100000:ℚ))
  have h0 : (((504972123/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight29Corner1.range
    (RatInterval.point (86423/100000:ℚ)) (RatInterval.point (144023/100000:ℚ))
    (RatInterval.point (144023/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight29Corner2 : MinorBoxPowers := ⟨⟨(30984089923594,31029335260718),(30984089923594,31029335260718)⟩,⟨(6357662432520,6361374263032),(6357662432520,6361374263032)⟩,⟨(30984089923594,31029335260718),(30984089923594,31029335260718)⟩,⟨(12722349147467,12733493026194),(12722349147467,12733493026194)⟩,⟨(251159160287436,251359877837079),(251740287029570,251941613291331)⟩⟩
private theorem minor310Cell0Weight29Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (504972123/10000000000 : ℝ)≤minorWeight p (144023/100000 : ℝ) (86423/100000 : ℝ) (144023/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (144023/100000:ℚ))
    (RatInterval.point_contains (86423/100000:ℚ)) (RatInterval.point_contains (144023/100000:ℚ))
  have h0 : (((504972123/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight29Corner2.range
    (RatInterval.point (144023/100000:ℚ)) (RatInterval.point (86423/100000:ℚ))
    (RatInterval.point (144023/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight29Corner3 : MinorBoxPowers := ⟨⟨(30984089923594,31029335260718),(30984089923594,31029335260718)⟩,⟨(30984089923594,31029335260718),(30984089923594,31029335260718)⟩,⟨(30984089923594,31029335260718),(30984089923594,31029335260718)⟩,⟨(22312594698402,22377807391503),(22312594698402,22377807391503)⟩,⟨(420899163918183,421289432503428),(421930664593024,422322145788390)⟩⟩
private theorem minor310Cell0Weight29Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (504972123/10000000000 : ℝ)≤minorWeight p (144023/100000 : ℝ) (144023/100000 : ℝ) (144023/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (144023/100000:ℚ))
    (RatInterval.point_contains (144023/100000:ℚ)) (RatInterval.point_contains (144023/100000:ℚ))
  have h0 : (((504972123/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight29Corner3.range
    (RatInterval.point (144023/100000:ℚ)) (RatInterval.point (144023/100000:ℚ))
    (RatInterval.point (144023/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight29 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(86423/100000:ℚ), (144023/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(86423/100000:ℚ), (144023/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(86423/100000:ℚ), (144023/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (504972123/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(86423/100000:ℚ), (144023/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight29Corner0Sound p hp) (minor310Cell0Weight29Corner1Sound p hp) (minor310Cell0Weight29Corner2Sound p hp) (minor310Cell0Weight29Corner3Sound p hp)


private def minor310Cell0Weight30Corner0 : MinorBoxPowers := ⟨⟨(3655593769068,3660337464221),(3655593769068,3660337464221)⟩,⟨(7086939113933,7090084472590),(7086939113933,7090084472590)⟩,⟨(13627715608430,13633159350745),(13627715608430,13633159350745)⟩,⟨(6185429087628,6196204441810),(6185429087628,6196204441810)⟩,⟨(44558070911683,44574573529593),(44598969637312,44615497546454)⟩⟩
private theorem minor310Cell0Weight30Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (293542729/2500000000 : ℝ)≤minorWeight p (216931/300000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (216931/300000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((293542729/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight30Corner0.range
    (RatInterval.point (216931/300000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight30Corner1 : MinorBoxPowers := ⟨⟨(3655593769068,3660337464221),(3655593769068,3660337464221)⟩,⟨(13627715608430,13633159350745),(13627715608430,13633159350745)⟩,⟨(13627715608430,13633159350745),(13627715608430,13633159350745)⟩,⟨(7806010952083,7813019454499),(7806010952083,7813019454499)⟩,⟨(66393522941190,66424677129633),(66449850391200,66481044981972)⟩⟩
private theorem minor310Cell0Weight30Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (293542729/2500000000 : ℝ)≤minorWeight p (216931/300000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (216931/300000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((293542729/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight30Corner1.range
    (RatInterval.point (216931/300000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight30Corner2 : MinorBoxPowers := ⟨⟨(9168991198125,9170016360748),(9168991198125,9170016360748)⟩,⟨(7086939113933,7090084472590),(7086939113933,7090084472590)⟩,⟨(13627715608430,13633159350745),(13627715608430,13633159350745)⟩,⟨(8578503540912,8583270460030),(8578503540912,8583270460030)⟩,⟨(62733785169262,62762340187538),(62767644074069,62796222901135)⟩⟩
private theorem minor310Cell0Weight30Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (293542729/2500000000 : ℝ)≤minorWeight p (291731/300000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (291731/300000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((293542729/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight30Corner2.range
    (RatInterval.point (291731/300000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight30Corner3 : MinorBoxPowers := ⟨⟨(9168991198125,9170016360748),(9168991198125,9170016360748)⟩,⟨(13627715608430,13633159350745),(13627715608430,13633159350745)⟩,⟨(13627715608430,13633159350745),(13627715608430,13633159350745)⟩,⟨(10822957782818,10826070696826),(10822957782818,10826070696826)⟩,⟨(87436131948013,87483128569791),(87484104884114,87531139189449)⟩⟩
private theorem minor310Cell0Weight30Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (293542729/2500000000 : ℝ)≤minorWeight p (291731/300000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (291731/300000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((293542729/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight30Corner3.range
    (RatInterval.point (291731/300000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight30 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(216931/300000:ℚ), (291731/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (293542729/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight30Corner0Sound p hp) (minor310Cell0Weight30Corner1Sound p hp) (minor310Cell0Weight30Corner2Sound p hp) (minor310Cell0Weight30Corner3Sound p hp)


private def minor310Cell0Weight31Corner0 : MinorBoxPowers := ⟨⟨(7086939113933,7090084472590),(7086939113933,7090084472590)⟩,⟨(7086939113933,7090084472590),(7086939113933,7090084472590)⟩,⟨(9168991198125,9170016360748),(9168991198125,9170016360748)⟩,⟨(7827539393823,7834489046404),(7827539393823,7834489046404)⟩,⟨(41452339739416,41466949653181),(41474134350621,41488757350364)⟩⟩
private theorem minor310Cell0Weight31Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1423096763/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (291731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (291731/300000:ℚ))
  have h0 : (((1423096763/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (291731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight31Corner1 : MinorBoxPowers := ⟨⟨(7086939113933,7090084472590),(7086939113933,7090084472590)⟩,⟨(13627715608430,13633159350745),(13627715608430,13633159350745)⟩,⟨(9168991198125,9170016360748),(9168991198125,9170016360748)⟩,⟨(9878354010761,9878792075126),(9878354010761,9878792075126)⟩,⟨(62733785169262,62762340187538),(62767644074069,62796222901135)⟩⟩
private theorem minor310Cell0Weight31Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1423096763/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (291731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (291731/300000:ℚ))
  have h0 : (((1423096763/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (291731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight31Corner2 : MinorBoxPowers := ⟨⟨(13627715608430,13633159350745),(13627715608430,13633159350745)⟩,⟨(7086939113933,7090084472590),(7086939113933,7090084472590)⟩,⟨(9168991198125,9170016360748),(9168991198125,9170016360748)⟩,⟨(9878354010761,9878792075126),(9878354010761,9878792075126)⟩,⟨(62733785169262,62762340187538),(62767644074069,62796222901135)⟩⟩
private theorem minor310Cell0Weight31Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1423096763/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (291731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (291731/300000:ℚ))
  have h0 : (((1423096763/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (291731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight31Corner3 : MinorBoxPowers := ⟨⟨(13627715608430,13633159350745),(13627715608430,13633159350745)⟩,⟨(13627715608430,13633159350745),(13627715608430,13633159350745)⟩,⟨(9168991198125,9170016360748),(9168991198125,9170016360748)⟩,⟨(12456528088242,12466481872828),(12456528088242,12466481872828)⟩,⟨(87436131948013,87483128569791),(87484104884114,87531139189449)⟩⟩
private theorem minor310Cell0Weight31Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1423096763/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (291731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (291731/300000:ℚ))
  have h0 : (((1423096763/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (291731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight31 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(216931/300000:ℚ), (291731/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1423096763/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(216931/300000:ℚ), (291731/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight31Corner0Sound p hp) (minor310Cell0Weight31Corner1Sound p hp) (minor310Cell0Weight31Corner2Sound p hp) (minor310Cell0Weight31Corner3Sound p hp)


private theorem minor310Cell0Weight32First (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (114569/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (114569/300000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (114569/300000 : ℝ)
  have h2 : (⟨(114569/300000:ℚ), (114569/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (114569/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (505862155109/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (114569/300000:ℚ) (503918117997,505862155109)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(30395857539443/5000000000000:ℚ), (60933455606231/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (60791715078886,60933455606231)) (right:=powerIntervalFromScaled (179/100:ℚ) (60791715078886,60933455606231)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(30395857539443/5000000000000:ℚ), (3071965888067/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(33435443293387/5000000000000:ℚ), (1695725170213/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(503918117997/10000000000000:ℚ), (505862155109/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (114569/300000:ℚ) (503918117997,505862155109)) (right:=powerIntervalFromScaled (114569/300000:ℚ) (503918117997,505862155109)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2066064283787/10000000000000:ℚ), (259507285571/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(32397414151103/5000000000000:ℚ), (65762942524733/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (32397414151103/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell0Weight32Second (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((114569/300000 : ℝ)^p+(179/100 : ℝ)^p) (114569/300000 : ℝ) := by
  let v0 : ℝ := (114569/300000 : ℝ)
  have h0 : (⟨(114569/300000:ℚ), (114569/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (114569/300000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(503918117997/10000000000000:ℚ), (505862155109/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (114569/300000:ℚ) (503918117997,505862155109)) (right:=powerIntervalFromScaled (114569/300000:ℚ) (503918117997,505862155109)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(30395857539443/5000000000000:ℚ), (60933455606231/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (60791715078886,60933455606231)) (right:=powerIntervalFromScaled (179/100:ℚ) (60791715078886,60933455606231)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(61295633196883/10000000000000:ℚ), (3071965888067/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(67425196516571/10000000000000:ℚ), (1695725170213/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2066064283787/10000000000000:ℚ), (259507285571/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(65349138232003/10000000000000:ℚ), (65762942524733/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (65349138232003/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell0Weight32Data : MinorBoxPowers := ⟨⟨(503918117997,505862155109),(503918117997,505862155109)⟩,⟨(503918117997,505862155109),(503918117997,505862155109)⟩,⟨(60791715078886,60933455606231),(60791715078886,60933455606231)⟩,⟨(1193813473024,1203042330986),(1193813473024,1203042330986)⟩,⟨(212233574419978,212394320059930),(213073157166376,213234747339748)⟩⟩

private theorem minor310Cell0Weight32 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (114569/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (114569/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(56684827/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (114569/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (114569/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell0Weight32First p hp y hy)
  have boundY : minorWeight p (114569/300000 : ℝ) y (179/100 : ℝ)≤minorWeight p (114569/300000 : ℝ) (114569/300000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (114569/300000 : ℝ) y,minorWeight_swap p (114569/300000 : ℝ) (114569/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(114569/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell0Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell0Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (114569/300000:ℚ)) (RatInterval.point_contains (114569/300000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell0Weight32Data.range (RatInterval.point (114569/300000:ℚ)) (RatInterval.point (114569/300000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((56684827/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell0Weight33First (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (114569/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (114569/300000 : ℝ)
  have h2 : (⟨(114569/300000:ℚ), (114569/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (114569/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(30395857539443/5000000000000:ℚ), (2344356277699/200000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (60791715078886,60933455606231)) (right:=powerIntervalFromScaled (221/100:ℚ) (116846591552870,117217813884950)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(30395857539443/5000000000000:ℚ), (14652226735619/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(33435443293387/5000000000000:ℚ), (32352116632247/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(503918117997/10000000000000:ℚ), (505862155109/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (114569/300000:ℚ) (503918117997,505862155109)) (right:=powerIntervalFromScaled (114569/300000:ℚ) (503918117997,505862155109)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2066064283787/10000000000000:ℚ), (259507285571/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(32397414151103/5000000000000:ℚ), (127342402245201/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (32397414151103/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell0Weight33Second (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((114569/300000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (114569/300000 : ℝ)
  have h0 : (⟨(114569/300000:ℚ), (114569/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (114569/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(503918117997/10000000000000:ℚ), (505862155109/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (114569/300000:ℚ) (503918117997,505862155109)) (right:=powerIntervalFromScaled (114569/300000:ℚ) (503918117997,505862155109)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(503918117997/10000000000000:ℚ), (505862155111/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(138577482449/2500000000000:ℚ), (558471819243/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(30395857539443/5000000000000:ℚ), (60933455606231/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (60791715078886,60933455606231)) (right:=powerIntervalFromScaled (179/100:ℚ) (60791715078886,60933455606231)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(31155753977929/1250000000000:ℚ), (250070901807973/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-249516591878177/10000000000000:ℚ), (-248687560004189/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-248687560004189/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell0Weight33Data : MinorBoxPowers := ⟨⟨(503918117997,505862155109),(503918117997,505862155109)⟩,⟨(60791715078886,60933455606231),(60791715078886,60933455606231)⟩,⟨(0,2),(0,2)⟩,⟨(6570796000941,6580801460631),(6570796000941,6580801460631)⟩,⟨(209338710119329,209496550163734),(210162499843268,210321165726236)⟩⟩

private theorem minor310Cell0Weight33 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (114569/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (114569/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(314361423/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (114569/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell0Weight33First p hp y hy)
  have boundY : minorWeight p (114569/300000 : ℝ) y (0 : ℝ)≤minorWeight p (114569/300000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (114569/300000 : ℝ) y,minorWeight_swap p (114569/300000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(114569/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell0Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell0Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (114569/300000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell0Weight33Data.range (RatInterval.point (114569/300000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((314361423/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell0Weight34Corner0 : MinorBoxPowers := ⟨⟨(5351388034229,5355701425829),(5351388034229,5355701425829)⟩,⟨(5351388034229,5355701425829),(5351388034229,5355701425829)⟩,⟨(34203491590249,34257807565115),(34203491590249,34257807565115)⟩,⟨(6409841103622,6420178345938),(6409841103622,6420178345938)⟩,⟨(124220227702664,124297811707777),(124512426807692,124590265854024)⟩⟩
private theorem minor310Cell0Weight34Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (432636551/10000000000 : ℝ)≤minorWeight p (245269/300000 : ℝ) (245269/300000 : ℝ) (446069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (245269/300000:ℚ))
    (RatInterval.point_contains (245269/300000:ℚ)) (RatInterval.point_contains (446069/300000:ℚ))
  have h0 : (((432636551/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight34Corner0.range
    (RatInterval.point (245269/300000:ℚ)) (RatInterval.point (245269/300000:ℚ))
    (RatInterval.point (446069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight34Corner1 : MinorBoxPowers := ⟨⟨(5351388034229,5355701425829),(5351388034229,5355701425829)⟩,⟨(34203491590249,34257807565115),(34203491590249,34257807565115)⟩,⟨(34203491590249,34257807565115),(34203491590249,34257807565115)⟩,⟨(12396024127716,12405709912046),(12396024127716,12405709912046)⟩,⟨(285550878583170,285788169694200),(286284728605395,286522811788489)⟩⟩
private theorem minor310Cell0Weight34Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (432636551/10000000000 : ℝ)≤minorWeight p (245269/300000 : ℝ) (446069/300000 : ℝ) (446069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (245269/300000:ℚ))
    (RatInterval.point_contains (446069/300000:ℚ)) (RatInterval.point_contains (446069/300000:ℚ))
  have h0 : (((432636551/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight34Corner1.range
    (RatInterval.point (245269/300000:ℚ)) (RatInterval.point (446069/300000:ℚ))
    (RatInterval.point (446069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight34Corner2 : MinorBoxPowers := ⟨⟨(34203491590249,34257807565115),(34203491590249,34257807565115)⟩,⟨(5351388034229,5355701425829),(5351388034229,5355701425829)⟩,⟨(34203491590249,34257807565115),(34203491590249,34257807565115)⟩,⟨(12396024127716,12405709912046),(12396024127716,12405709912046)⟩,⟨(285550878583170,285788169694200),(286284728605395,286522811788489)⟩⟩
private theorem minor310Cell0Weight34Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (432636551/10000000000 : ℝ)≤minorWeight p (446069/300000 : ℝ) (245269/300000 : ℝ) (446069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (446069/300000:ℚ))
    (RatInterval.point_contains (245269/300000:ℚ)) (RatInterval.point_contains (446069/300000:ℚ))
  have h0 : (((432636551/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight34Corner2.range
    (RatInterval.point (446069/300000:ℚ)) (RatInterval.point (245269/300000:ℚ))
    (RatInterval.point (446069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight34Corner3 : MinorBoxPowers := ⟨⟨(34203491590249,34257807565115),(34203491590249,34257807565115)⟩,⟨(34203491590249,34257807565115),(34203491590249,34257807565115)⟩,⟨(34203491590249,34257807565115),(34203491590249,34257807565115)⟩,⟨(23934134831661,24010211163397),(23934134831661,24010211163397)⟩,⟨(496812511182912,497293603569503),(498136623439354,498619326936299)⟩⟩
private theorem minor310Cell0Weight34Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (432636551/10000000000 : ℝ)≤minorWeight p (446069/300000 : ℝ) (446069/300000 : ℝ) (446069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (446069/300000:ℚ))
    (RatInterval.point_contains (446069/300000:ℚ)) (RatInterval.point_contains (446069/300000:ℚ))
  have h0 : (((432636551/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight34Corner3.range
    (RatInterval.point (446069/300000:ℚ)) (RatInterval.point (446069/300000:ℚ))
    (RatInterval.point (446069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight34 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(245269/300000:ℚ), (446069/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(245269/300000:ℚ), (446069/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(245269/300000:ℚ), (446069/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (432636551/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(245269/300000:ℚ), (446069/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight34Corner0Sound p hp) (minor310Cell0Weight34Corner1Sound p hp) (minor310Cell0Weight34Corner2Sound p hp) (minor310Cell0Weight34Corner3Sound p hp)


private def minor310Cell0Weight35Corner0 : MinorBoxPowers := ⟨⟨(3400347593061,3405077658543),(3400347593061,3405077658543)⟩,⟨(6724720127055,6728159580922),(6724720127055,6728159580922)⟩,⟨(14209404263022,14215847055637),(14209404263022,14215847055637)⟩,⟨(5916784051949,5928045048312),(5916784051949,5928045048312)⟩,⟨(44448400369993,44464835215063),(44493180268982,44509642778481)⟩⟩
private theorem minor310Cell0Weight35Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (276580533/2500000000 : ℝ)≤minorWeight p (211931/300000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (211931/300000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((276580533/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight35Corner0.range
    (RatInterval.point (211931/300000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight35Corner1 : MinorBoxPowers := ⟨⟨(3400347593061,3405077658543),(3400347593061,3405077658543)⟩,⟨(14209404263022,14215847055637),(14209404263022,14215847055637)⟩,⟨(14209404263022,14215847055637),(14209404263022,14215847055637)⟩,⟨(7721711045899,7728947918939),(7721711045899,7728947918939)⟩,⟨(69697898477057,69731442529654),(69762635510006,69796226777356)⟩⟩
private theorem minor310Cell0Weight35Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (276580533/2500000000 : ℝ)≤minorWeight p (211931/300000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (211931/300000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((276580533/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight35Corner1.range
    (RatInterval.point (211931/300000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight35Corner2 : MinorBoxPowers := ⟨⟨(9665629182119,9666052796116),(9665629182119,9666052796116)⟩,⟨(6724720127055,6728159580922),(6724720127055,6728159580922)⟩,⟨(14209404263022,14215847055637),(14209404263022,14215847055637)⟩,⟨(8579375349610,8584139592533),(8579375349610,8584139592533)⟩,⟨(65275867937814,65306222922839),(65312749573406,65343130856167)⟩⟩
private theorem minor310Cell0Weight35Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (276580533/2500000000 : ℝ)≤minorWeight p (296731/300000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (296731/300000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((276580533/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight35Corner2.range
    (RatInterval.point (296731/300000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight35Corner3 : MinorBoxPowers := ⟨⟨(9665629182119,9666052796116),(9665629182119,9666052796116)⟩,⟨(14209404263022,14215847055637),(14209404263022,14215847055637)⟩,⟨(14209404263022,14215847055637),(14209404263022,14215847055637)⟩,⟨(11191947311277,11196531227499),(11191947311277,11196531227499)⟩,⟨(94223054097274,94275445201081),(94278294216399,94330729736710)⟩⟩
private theorem minor310Cell0Weight35Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (276580533/2500000000 : ℝ)≤minorWeight p (296731/300000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (296731/300000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((276580533/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight35Corner3.range
    (RatInterval.point (296731/300000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight35 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(211931/300000:ℚ), (296731/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (276580533/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight35Corner0Sound p hp) (minor310Cell0Weight35Corner1Sound p hp) (minor310Cell0Weight35Corner2Sound p hp) (minor310Cell0Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell0Weight36Corner0 : MinorBoxPowers := ⟨⟨(6724720127055,6728159580922),(6724720127055,6728159580922)⟩,⟨(6724720127055,6728159580922),(6724720127055,6728159580922)⟩,⟨(9665629182119,9666052796116),(9665629182119,9666052796116)⟩,⟨(7540805516193,7548521193552),(7540805516193,7548521193552)⟩,⟨(40776022064873,40790227321906),(40797632854158,40811850998656)⟩⟩
private theorem minor310Cell0Weight36Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1360274183/10000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (296731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (296731/300000:ℚ))
  have h0 : (((1360274183/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (296731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight36Corner1 : MinorBoxPowers := ⟨⟨(6724720127055,6728159580922),(6724720127055,6728159580922)⟩,⟨(14209404263022,14215847055637),(14209404263022,14215847055637)⟩,⟨(9665629182119,9666052796116),(9665629182119,9666052796116)⟩,⟨(9841143556724,9841714544087),(9841143556724,9841714544087)⟩,⟨(65275867937814,65306222922839),(65312749573406,65343130856167)⟩⟩
private theorem minor310Cell0Weight36Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1360274183/10000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (296731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (296731/300000:ℚ))
  have h0 : (((1360274183/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (296731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight36Corner2 : MinorBoxPowers := ⟨⟨(14209404263022,14215847055637),(14209404263022,14215847055637)⟩,⟨(6724720127055,6728159580922),(6724720127055,6728159580922)⟩,⟨(9665629182119,9666052796116),(9665629182119,9666052796116)⟩,⟨(9841143556724,9841714544087),(9841143556724,9841714544087)⟩,⟨(65275867937814,65306222922839),(65312749573406,65343130856167)⟩⟩
private theorem minor310Cell0Weight36Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1360274183/10000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (296731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (296731/300000:ℚ))
  have h0 : (((1360274183/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (296731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight36Corner3 : MinorBoxPowers := ⟨⟨(14209404263022,14215847055637),(14209404263022,14215847055637)⟩,⟨(14209404263022,14215847055637),(14209404263022,14215847055637)⟩,⟨(9665629182119,9666052796116),(9665629182119,9666052796116)⟩,⟨(12831565638315,12843204389252),(12831565638315,12843204389252)⟩,⟨(94223054097274,94275445201081),(94278294216399,94330729736710)⟩⟩
private theorem minor310Cell0Weight36Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1360274183/10000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (296731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (296731/300000:ℚ))
  have h0 : (((1360274183/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (296731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight36 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(211931/300000:ℚ), (296731/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1360274183/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(211931/300000:ℚ), (296731/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight36Corner0Sound p hp) (minor310Cell0Weight36Corner1Sound p hp) (minor310Cell0Weight36Corner2Sound p hp) (minor310Cell0Weight36Corner3Sound p hp)


private theorem minor310Cell0Weight37First (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (124069/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (124069/300000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (124069/300000 : ℝ)
  have h2 : (⟨(124069/300000:ℚ), (124069/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (124069/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (161890100499/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (124069/300000:ℚ) (645277396029,647560401996)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(28844251562161/5000000000000:ℚ), (57819099153913/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (57688503124322,57819099153913)) (right:=powerIntervalFromScaled (44/25:ℚ) (57688503124322,57819099153913)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(28844251562161/5000000000000:ℚ), (58466659555909/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(31728676718377/5000000000000:ℚ), (16136798037431/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(645277396029/10000000000000:ℚ), (161890100499/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (124069/300000:ℚ) (645277396029,647560401996)) (right:=powerIntervalFromScaled (124069/300000:ℚ) (645277396029,647560401996)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1322818661859/5000000000000:ℚ), (20762405389/78125000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(30399882773481/5000000000000:ℚ), (30950777413003/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (30399882773481/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell0Weight37Second (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((124069/300000 : ℝ)^p+(44/25 : ℝ)^p) (124069/300000 : ℝ) := by
  let v0 : ℝ := (124069/300000 : ℝ)
  have h0 : (⟨(124069/300000:ℚ), (124069/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (124069/300000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(645277396029/10000000000000:ℚ), (161890100499/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (124069/300000:ℚ) (645277396029,647560401996)) (right:=powerIntervalFromScaled (124069/300000:ℚ) (645277396029,647560401996)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(28844251562161/5000000000000:ℚ), (57819099153913/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (57688503124322,57819099153913)) (right:=powerIntervalFromScaled (44/25:ℚ) (57688503124322,57819099153913)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(58333780520351/10000000000000:ℚ), (58466659555909/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(32083579286193/5000000000000:ℚ), (16136798037431/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1322818661859/5000000000000:ℚ), (20762405389/78125000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(30754785341297/5000000000000:ℚ), (30950777413003/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (30754785341297/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell0Weight37Data : MinorBoxPowers := ⟨⟨(645277396029,647560401996),(645277396029,647560401996)⟩,⟨(645277396029,647560401996),(645277396029,647560401996)⟩,⟨(57688503124322,57819099153913),(57688503124322,57819099153913)⟩,⟨(1423392902052,1433482711827),(1423392902052,1433482711827)⟩,⟨(196238158046962,196382975220659),(196993109307092,197138671198732)⟩⟩

private theorem minor310Cell0Weight37 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (124069/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (124069/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(73048113/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (124069/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (124069/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell0Weight37First p hp y hy)
  have boundY : minorWeight p (124069/300000 : ℝ) y (44/25 : ℝ)≤minorWeight p (124069/300000 : ℝ) (124069/300000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (124069/300000 : ℝ) y,minorWeight_swap p (124069/300000 : ℝ) (124069/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(124069/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell0Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell0Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (124069/300000:ℚ)) (RatInterval.point_contains (124069/300000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell0Weight37Data.range (RatInterval.point (124069/300000:ℚ)) (RatInterval.point (124069/300000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((73048113/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell0Weight38First (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (124069/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (124069/300000 : ℝ)
  have h2 : (⟨(124069/300000:ℚ), (124069/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (124069/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(28844251562161/5000000000000:ℚ), (122227758915881/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (57688503124322,57819099153913)) (right:=powerIntervalFromScaled (56/25:ℚ) (121834099260466,122227758915881)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(28844251562161/5000000000000:ℚ), (122227758915883/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(31728676718377/5000000000000:ℚ), (26987889168627/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(645277396029/10000000000000:ℚ), (161890100499/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (124069/300000:ℚ) (645277396029,647560401996)) (right:=powerIntervalFromScaled (124069/300000:ℚ) (645277396029,647560401996)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1322818661859/5000000000000:ℚ), (20762405389/78125000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(30399882773481/5000000000000:ℚ), (132293808519417/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (30399882773481/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell0Weight38Second (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((124069/300000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (124069/300000 : ℝ)
  have h0 : (⟨(124069/300000:ℚ), (124069/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (124069/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(645277396029/10000000000000:ℚ), (161890100499/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (124069/300000:ℚ) (645277396029,647560401996)) (right:=powerIntervalFromScaled (124069/300000:ℚ) (645277396029,647560401996)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(645277396029/10000000000000:ℚ), (323780200999/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(709805135631/10000000000000:ℚ), (357453341903/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(28844251562161/5000000000000:ℚ), (57819099153913/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (57688503124322,57819099153913)) (right:=powerIntervalFromScaled (44/25:ℚ) (57688503124322,57819099153913)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(5913071570243/250000000000:ℚ), (237289582927659/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-59144944448007/2500000000000:ℚ), (-117903978062957/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-117903978062957/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell0Weight38Data : MinorBoxPowers := ⟨⟨(645277396029,647560401996),(645277396029,647560401996)⟩,⟨(57688503124322,57819099153913),(57688503124322,57819099153913)⟩,⟨(0,2),(0,2)⟩,⟨(7042200457491,7051153422914),(7042200457491,7051153422914)⟩,⟨(192650100121629,192791387770325),(193386785587264,193528796561328)⟩⟩

private theorem minor310Cell0Weight38 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (124069/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (124069/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(366008293/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (124069/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell0Weight38First p hp y hy)
  have boundY : minorWeight p (124069/300000 : ℝ) y (0 : ℝ)≤minorWeight p (124069/300000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (124069/300000 : ℝ) y,minorWeight_swap p (124069/300000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(124069/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell0Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell0Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (124069/300000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell0Weight38Data.range (RatInterval.point (124069/300000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((366008293/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell0Weight39Corner0 : MinorBoxPowers := ⟨⟨(4458985959580,4463629304913),(4458985959580,4463629304913)⟩,⟨(4458985959580,4463629304913),(4458985959580,4463629304913)⟩,⟨(37642227953778,37706665408027),(37642227953778,37706665408027)⟩,⟨(5629729634062,5641460727113),(5629729634062,5641460727113)⟩,⟨(131989995844760,132074418352748),(132340756111038,132425490066053)⟩⟩
private theorem minor310Cell0Weight39Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (4600057/125000000 : ℝ)≤minorWeight p (231269/300000 : ℝ) (231269/300000 : ℝ) (460069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (231269/300000:ℚ))
    (RatInterval.point_contains (231269/300000:ℚ)) (RatInterval.point_contains (460069/300000:ℚ))
  have h0 : (((4600057/125000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight39Corner0.range
    (RatInterval.point (231269/300000:ℚ)) (RatInterval.point (231269/300000:ℚ))
    (RatInterval.point (460069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight39Corner1 : MinorBoxPowers := ⟨⟨(4458985959580,4463629304913),(4458985959580,4463629304913)⟩,⟨(37642227953778,37706665408027),(37642227953778,37706665408027)⟩,⟨(37642227953778,37706665408027),(37642227953778,37706665408027)⟩,⟨(12021749450769,12029801576116),(12021749450769,12029801576116)⟩,⟨(325477226059812,325758260767939),(326391874304196,326673925950925)⟩⟩
private theorem minor310Cell0Weight39Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (4600057/125000000 : ℝ)≤minorWeight p (231269/300000 : ℝ) (460069/300000 : ℝ) (460069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (231269/300000:ℚ))
    (RatInterval.point_contains (460069/300000:ℚ)) (RatInterval.point_contains (460069/300000:ℚ))
  have h0 : (((4600057/125000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight39Corner1.range
    (RatInterval.point (231269/300000:ℚ)) (RatInterval.point (460069/300000:ℚ))
    (RatInterval.point (460069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight39Corner2 : MinorBoxPowers := ⟨⟨(37642227953778,37706665408027),(37642227953778,37706665408027)⟩,⟨(4458985959580,4463629304913),(4458985959580,4463629304913)⟩,⟨(37642227953778,37706665408027),(37642227953778,37706665408027)⟩,⟨(12021749450769,12029801576116),(12021749450769,12029801576116)⟩,⟨(325477226059812,325758260767939),(326391874304196,326673925950925)⟩⟩
private theorem minor310Cell0Weight39Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (4600057/125000000 : ℝ)≤minorWeight p (460069/300000 : ℝ) (231269/300000 : ℝ) (460069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (460069/300000:ℚ))
    (RatInterval.point_contains (231269/300000:ℚ)) (RatInterval.point_contains (460069/300000:ℚ))
  have h0 : (((4600057/125000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight39Corner2.range
    (RatInterval.point (460069/300000:ℚ)) (RatInterval.point (231269/300000:ℚ))
    (RatInterval.point (460069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight39Corner3 : MinorBoxPowers := ⟨⟨(37642227953778,37706665408027),(37642227953778,37706665408027)⟩,⟨(37642227953778,37706665408027),(37642227953778,37706665408027)⟩,⟨(37642227953778,37706665408027),(37642227953778,37706665408027)⟩,⟨(25617914729522,25705697318941),(25617914729522,25705697318941)⟩,⟨(583420052177055,584008268306676),(585096298149446,585686620726508)⟩⟩
private theorem minor310Cell0Weight39Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (4600057/125000000 : ℝ)≤minorWeight p (460069/300000 : ℝ) (460069/300000 : ℝ) (460069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (460069/300000:ℚ))
    (RatInterval.point_contains (460069/300000:ℚ)) (RatInterval.point_contains (460069/300000:ℚ))
  have h0 : (((4600057/125000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight39Corner3.range
    (RatInterval.point (460069/300000:ℚ)) (RatInterval.point (460069/300000:ℚ))
    (RatInterval.point (460069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight39 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(231269/300000:ℚ), (460069/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(231269/300000:ℚ), (460069/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(231269/300000:ℚ), (460069/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (4600057/125000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(231269/300000:ℚ), (460069/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight39Corner0Sound p hp) (minor310Cell0Weight39Corner1Sound p hp) (minor310Cell0Weight39Corner2Sound p hp) (minor310Cell0Weight39Corner3Sound p hp)


private def minor310Cell0Weight40Corner0 : MinorBoxPowers := ⟨⟨(3157462146742,3162156321450),(3157462146742,3162156321450)⟩,⟨(6375261415456,6378960797202),(6375261415456,6378960797202)⟩,⟨(14807685120352,14815187565988),(14807685120352,14815187565988)⟩,⟨(5654514626619,5666207181131),(5654514626619,5666207181131)⟩,⟨(44466591379599,44483037461485),(44515314106165,44531790293785)⟩⟩
private theorem minor310Cell0Weight40Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (520271103/5000000000 : ℝ)≤minorWeight p (68977/100000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (68977/100000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((520271103/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight40Corner0.range
    (RatInterval.point (68977/100000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight40Corner1 : MinorBoxPowers := ⟨⟨(3157462146742,3162156321450),(3157462146742,3162156321450)⟩,⟨(14807685120352,14815187565988),(14807685120352,14815187565988)⟩,⟨(14807685120352,14815187565988),(14807685120352,14815187565988)⟩,⟨(7632116311619,7639592252783),(7632116311619,7639592252783)⟩,⟨(73237434473748,73273581534898),(73311292013026,73347493848878)⟩⟩
private theorem minor310Cell0Weight40Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (520271103/5000000000 : ℝ)≤minorWeight p (68977/100000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (68977/100000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((520271103/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight40Corner1.range
    (RatInterval.point (68977/100000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight40Corner2 : MinorBoxPowers := ⟨⟨(10179955976938,10180190257776),(10179955976938,10180190257776)⟩,⟨(6375261415456,6378960797202),(6375261415456,6378960797202)⟩,⟨(14807685120352,14815187565988),(14807685120352,14815187565988)⟩,⟨(8574806381309,8579584646053),(8574806381309,8579584646053)⟩,⟨(68029647812749,68061980341136),(68071263350750,68103625978988)⟩⟩
private theorem minor310Cell0Weight40Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (520271103/5000000000 : ℝ)≤minorWeight p (100577/100000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (100577/100000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((520271103/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight40Corner2.range
    (RatInterval.point (100577/100000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight40Corner3 : MinorBoxPowers := ⟨⟨(10179955976938,10180190257776),(10179955976938,10180190257776)⟩,⟨(14807685120352,14815187565988),(14807685120352,14815187565988)⟩,⟨(14807685120352,14815187565988),(14807685120352,14815187565988)⟩,⟨(11567619449628,11573746638428),(11567619449628,11573746638428)⟩,⟨(101430816715405,101489069482129),(101495979134883,101554285488021)⟩⟩
private theorem minor310Cell0Weight40Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (520271103/5000000000 : ℝ)≤minorWeight p (100577/100000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (100577/100000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((520271103/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight40Corner3.range
    (RatInterval.point (100577/100000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight40 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(68977/100000:ℚ), (100577/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (520271103/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight40Corner0Sound p hp) (minor310Cell0Weight40Corner1Sound p hp) (minor310Cell0Weight40Corner2Sound p hp) (minor310Cell0Weight40Corner3Sound p hp)


private def minor310Cell0Weight41Corner0 : MinorBoxPowers := ⟨⟨(6375261415456,6378960797202),(6375261415456,6378960797202)⟩,⟨(6375261415456,6378960797202),(6375261415456,6378960797202)⟩,⟨(10179955976938,10180190257776),(10179955976938,10180190257776)⟩,⟨(7259915490245,7268343377138),(7259915490245,7268343377138)⟩,⟨(40231289113127,40245170464000),(40253755809785,40267650483692)⟩⟩
private theorem minor310Cell0Weight41Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (260209193/2000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (100577/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (100577/100000:ℚ))
  have h0 : (((260209193/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (100577/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight41Corner1 : MinorBoxPowers := ⟨⟨(6375261415456,6378960797202),(6375261415456,6378960797202)⟩,⟨(14807685120352,14815187565988),(14807685120352,14815187565988)⟩,⟨(10179955976938,10180190257776),(10179955976938,10180190257776)⟩,⟨(9798987728006,9799708690403),(9798987728006,9799708690403)⟩,⟨(68029647812749,68061980341136),(68071263350750,68103625978988)⟩⟩
private theorem minor310Cell0Weight41Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (260209193/2000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (100577/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (100577/100000:ℚ))
  have h0 : (((260209193/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (100577/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight41Corner2 : MinorBoxPowers := ⟨⟨(14807685120352,14815187565988),(14807685120352,14815187565988)⟩,⟨(6375261415456,6378960797202),(6375261415456,6378960797202)⟩,⟨(10179955976938,10180190257776),(10179955976938,10180190257776)⟩,⟨(9798987728006,9799708690403),(9798987728006,9799708690403)⟩,⟨(68029647812749,68061980341136),(68071263350750,68103625978988)⟩⟩
private theorem minor310Cell0Weight41Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (260209193/2000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (100577/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (100577/100000:ℚ))
  have h0 : (((260209193/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (100577/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight41Corner3 : MinorBoxPowers := ⟨⟨(14807685120352,14815187565988),(14807685120352,14815187565988)⟩,⟨(14807685120352,14815187565988),(14807685120352,14815187565988)⟩,⟨(10179955976938,10180190257776),(10179955976938,10180190257776)⟩,⟨(13212679345723,13226071380948),(13212679345723,13226071380948)⟩,⟨(101430816715405,101489069482129),(101495979134883,101554285488021)⟩⟩
private theorem minor310Cell0Weight41Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (260209193/2000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (100577/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (100577/100000:ℚ))
  have h0 : (((260209193/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (100577/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight41 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(68977/100000:ℚ), (100577/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (260209193/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(68977/100000:ℚ), (100577/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight41Corner0Sound p hp) (minor310Cell0Weight41Corner1Sound p hp) (minor310Cell0Weight41Corner2Sound p hp) (minor310Cell0Weight41Corner3Sound p hp)


private theorem minor310Cell0Weight42First (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (44523/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (44523/100000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (44523/100000 : ℝ)
  have h2 : (⟨(44523/100000:ℚ), (44523/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44523/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (813976190129/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (44523/100000:ℚ) (811345887296,813976190129)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(54694407207989/10000000000000:ℚ), (54814455464007/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (54694407207989,54814455464007)) (right:=powerIntervalFromScaled (173/100:ℚ) (54694407207989,54814455464007)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(54694407207989/10000000000000:ℚ), (6953553956767/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(60163847928787/10000000000000:ℚ), (61413788546167/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(12677279489/156250000000:ℚ), (813976190129/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44523/100000:ℚ) (811345887296,813976190129)) (right:=powerIntervalFromScaled (44523/100000:ℚ) (811345887296,813976190129)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3326518137913/10000000000000:ℚ), (334055828429/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(56823289644497/10000000000000:ℚ), (29043635204127/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (56823289644497/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell0Weight42Second (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((44523/100000 : ℝ)^p+(173/100 : ℝ)^p) (44523/100000 : ℝ) := by
  let v0 : ℝ := (44523/100000 : ℝ)
  have h0 : (⟨(44523/100000:ℚ), (44523/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44523/100000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(12677279489/156250000000:ℚ), (813976190129/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44523/100000:ℚ) (811345887296,813976190129)) (right:=powerIntervalFromScaled (44523/100000:ℚ) (811345887296,813976190129)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(54694407207989/10000000000000:ℚ), (54814455464007/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (54694407207989,54814455464007)) (right:=powerIntervalFromScaled (173/100:ℚ) (54694407207989,54814455464007)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(11101150619057/2000000000000:ℚ), (6953553956767/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(61056328404813/10000000000000:ℚ), (61413788546167/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(3326518137913/10000000000000:ℚ), (334055828429/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(57715770120523/10000000000000:ℚ), (29043635204127/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (57715770120523/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell0Weight42Data : MinorBoxPowers := ⟨⟨(811345887296,813976190129),(811345887296,813976190129)⟩,⟨(811345887296,813976190129),(811345887296,813976190129)⟩,⟨(54694407207989,54814455464007),(54694407207989,54814455464007)⟩,⟨(1675229834830,1686109299035),(1675229834830,1686109299035)⟩,⟨(181609484729154,181740017239750),(182287826857552,182419015470033)⟩⟩

private theorem minor310Cell0Weight42 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (44523/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (44523/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(4642129/500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (44523/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (44523/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell0Weight42First p hp y hy)
  have boundY : minorWeight p (44523/100000 : ℝ) y (173/100 : ℝ)≤minorWeight p (44523/100000 : ℝ) (44523/100000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (44523/100000 : ℝ) y,minorWeight_swap p (44523/100000 : ℝ) (44523/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(44523/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell0Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell0Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (44523/100000:ℚ)) (RatInterval.point_contains (44523/100000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell0Weight42Data.range (RatInterval.point (44523/100000:ℚ)) (RatInterval.point (44523/100000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((4642129/500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell0Weight43First (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (44523/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (44523/100000 : ℝ)
  have h2 : (⟨(44523/100000:ℚ), (44523/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44523/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(54694407207989/10000000000000:ℚ), (63690442328973/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (54694407207989,54814455464007)) (right:=powerIntervalFromScaled (227/100:ℚ) (126963871628708,127380884657946)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(54694407207989/10000000000000:ℚ), (31845221164487/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(60163847928787/10000000000000:ℚ), (1125027973299/80000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(12677279489/156250000000:ℚ), (813976190129/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44523/100000:ℚ) (811345887296,813976190129)) (right:=powerIntervalFromScaled (44523/100000:ℚ) (811345887296,813976190129)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3326518137913/10000000000000:ℚ), (334055828429/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(56823289644497/10000000000000:ℚ), (68650989262231/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (56823289644497/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell0Weight43Second (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((44523/100000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (44523/100000 : ℝ)
  have h0 : (⟨(44523/100000:ℚ), (44523/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44523/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(12677279489/156250000000:ℚ), (813976190129/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44523/100000:ℚ) (811345887296,813976190129)) (right:=powerIntervalFromScaled (44523/100000:ℚ) (811345887296,813976190129)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(12677279489/156250000000:ℚ), (813976190131/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(35699219041/400000000000:ℚ), (179725942781/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(54694407207989/10000000000000:ℚ), (54814455464007/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (54694407207989,54814455464007)) (right:=powerIntervalFromScaled (173/100:ℚ) (54694407207989,54814455464007)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(112123534776377/5000000000000:ℚ), (44991705044857/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-11203302237413/500000000000:ℚ), (-223348439838849/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-223348439838849/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell0Weight43Data : MinorBoxPowers := ⟨⟨(811345887296,813976190129),(811345887296,813976190129)⟩,⟨(54694407207989,54814455464007),(54694407207989,54814455464007)⟩,⟨(0,2),(0,2)⟩,⟨(7496181569560,7504012956448),(7496181569560,7504012956448)⟩,⟨(177242132599361,177368456099358),(177899736231258,178026691801799)⟩⟩

private theorem minor310Cell0Weight43 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (44523/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (44523/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(105844091/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (44523/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell0Weight43First p hp y hy)
  have boundY : minorWeight p (44523/100000 : ℝ) y (0 : ℝ)≤minorWeight p (44523/100000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (44523/100000 : ℝ) y,minorWeight_swap p (44523/100000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(44523/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell0Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell0Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (44523/100000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell0Weight43Data.range (RatInterval.point (44523/100000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((105844091/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell0Weight44Corner0 : MinorBoxPowers := ⟨⟨(3673302457975,3678046227601),(3673302457975,3678046227601)⟩,⟨(3673302457975,3678046227601),(3673302457975,3678046227601)⟩,⟨(41307882932717,41383557223295),(41307882932717,41383557223295)⟩,⟨(4904642259235,4917318327498),(4904642259235,4917318327498)⟩,⟨(142099732599618,142193222088530),(142517192090460,142611059906556)⟩⟩
private theorem minor310Cell0Weight44Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (310999819/10000000000 : ℝ)≤minorWeight p (72423/100000 : ℝ) (72423/100000 : ℝ) (158023/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (72423/100000:ℚ))
    (RatInterval.point_contains (72423/100000:ℚ)) (RatInterval.point_contains (158023/100000:ℚ))
  have h0 : (((310999819/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight44Corner0.range
    (RatInterval.point (72423/100000:ℚ)) (RatInterval.point (72423/100000:ℚ))
    (RatInterval.point (158023/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight44Corner1 : MinorBoxPowers := ⟨⟨(3673302457975,3678046227601),(3673302457975,3678046227601)⟩,⟨(41307882932717,41383557223295),(41307882932717,41383557223295)⟩,⟨(41307882932717,41383557223295),(41307882932717,41383557223295)⟩,⟨(11599960076538,11606222225167),(11599960076538,11606222225167)⟩,⟨(371526965505190,371859956505444),(372655003671819,372989285931016)⟩⟩
private theorem minor310Cell0Weight44Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (310999819/10000000000 : ℝ)≤minorWeight p (72423/100000 : ℝ) (158023/100000 : ℝ) (158023/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (72423/100000:ℚ))
    (RatInterval.point_contains (158023/100000:ℚ)) (RatInterval.point_contains (158023/100000:ℚ))
  have h0 : (((310999819/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight44Corner1.range
    (RatInterval.point (72423/100000:ℚ)) (RatInterval.point (158023/100000:ℚ))
    (RatInterval.point (158023/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight44Corner2 : MinorBoxPowers := ⟨⟨(41307882932717,41383557223295),(41307882932717,41383557223295)⟩,⟨(3673302457975,3678046227601),(3673302457975,3678046227601)⟩,⟨(41307882932717,41383557223295),(41307882932717,41383557223295)⟩,⟨(11599960076538,11606222225167),(11599960076538,11606222225167)⟩,⟨(371526965505190,371859956505444),(372655003671819,372989285931016)⟩⟩
private theorem minor310Cell0Weight44Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (310999819/10000000000 : ℝ)≤minorWeight p (158023/100000 : ℝ) (72423/100000 : ℝ) (158023/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (158023/100000:ℚ))
    (RatInterval.point_contains (72423/100000:ℚ)) (RatInterval.point_contains (158023/100000:ℚ))
  have h0 : (((310999819/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight44Corner2.range
    (RatInterval.point (158023/100000:ℚ)) (RatInterval.point (72423/100000:ℚ))
    (RatInterval.point (158023/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight44Corner3 : MinorBoxPowers := ⟨⟨(41307882932717,41383557223295),(41307882932717,41383557223295)⟩,⟨(41307882932717,41383557223295),(41307882932717,41383557223295)⟩,⟨(41307882932717,41383557223295),(41307882932717,41383557223295)⟩,⟨(27364320309481,27464672695800),(27364320309481,27464672695800)⟩,⟨(681832973533828,682546777453278),(683929519624279,684646039303538)⟩⟩
private theorem minor310Cell0Weight44Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (310999819/10000000000 : ℝ)≤minorWeight p (158023/100000 : ℝ) (158023/100000 : ℝ) (158023/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (158023/100000:ℚ))
    (RatInterval.point_contains (158023/100000:ℚ)) (RatInterval.point_contains (158023/100000:ℚ))
  have h0 : (((310999819/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight44Corner3.range
    (RatInterval.point (158023/100000:ℚ)) (RatInterval.point (158023/100000:ℚ))
    (RatInterval.point (158023/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight44 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(72423/100000:ℚ), (158023/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(72423/100000:ℚ), (158023/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(72423/100000:ℚ), (158023/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (310999819/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(72423/100000:ℚ), (158023/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight44Corner0Sound p hp) (minor310Cell0Weight44Corner1Sound p hp) (minor310Cell0Weight44Corner2Sound p hp) (minor310Cell0Weight44Corner3Sound p hp)


private def minor310Cell0Weight45Corner0 : MinorBoxPowers := ⟨⟨(2926615880834,2931253630372),(2926615880834,2931253630372)⟩,⟨(6038323069104,6042249712481),(6038323069104,6042249712481)⟩,⟨(15422802781429,15431427275454),(15422802781429,15431427275454)⟩,⟨(5398594853563,5410666098266),(5398594853563,5410666098266)⟩,⟨(44611735017147,44628270822136),(44664490862891,44681059308873)⟩⟩
private theorem minor310Cell0Weight45Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (977022821/10000000000 : ℝ)≤minorWeight p (201931/300000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (201931/300000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((977022821/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight45Corner0.range
    (RatInterval.point (201931/300000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight45Corner1 : MinorBoxPowers := ⟨⟨(2926615880834,2931253630372),(2926615880834,2931253630372)⟩,⟨(15422802781429,15431427275454),(15422802781429,15431427275454)⟩,⟨(15422802781429,15431427275454),(15422802781429,15431427275454)⟩,⟨(7537245447098,7544970390791),(7537245447098,7544970390791)⟩,⟨(77022241029016,77061218376202),(77105989042992,77145029547279)⟩⟩
private theorem minor310Cell0Weight45Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (977022821/10000000000 : ℝ)≤minorWeight p (201931/300000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (201931/300000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((977022821/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight45Corner1.range
    (RatInterval.point (201931/300000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight45Corner2 : MinorBoxPowers := ⟨⟨(10712057344876,10713008132179),(10712057344876,10713008132179)⟩,⟨(6038323069104,6042249712481),(6038323069104,6042249712481)⟩,⟨(15422802781429,15431427275454),(15422802781429,15431427275454)⟩,⟨(8564797455394,8569606406042),(8564797455394,8569606406042)⟩,⟨(71003590645924,71038089844825),(71053580899129,71088116786204)⟩⟩
private theorem minor310Cell0Weight45Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (977022821/10000000000 : ℝ)≤minorWeight p (306731/300000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (306731/300000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((977022821/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight45Corner2.range
    (RatInterval.point (306731/300000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight45Corner3 : MinorBoxPowers := ⟨⟨(10712057344876,10713008132179),(10712057344876,10713008132179)⟩,⟨(15422802781429,15431427275454),(15422802781429,15431427275454)⟩,⟨(15422802781429,15431427275454),(15422802781429,15431427275454)⟩,⟨(11949993849192,11957737592291),(11949993849192,11957737592291)⟩,⟨(109078047607134,109142658244041),(109158189266442,109222867253685)⟩⟩
private theorem minor310Cell0Weight45Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (977022821/10000000000 : ℝ)≤minorWeight p (306731/300000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (306731/300000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((977022821/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight45Corner3.range
    (RatInterval.point (306731/300000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight45 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(201931/300000:ℚ), (306731/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (977022821/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight45Corner0Sound p hp) (minor310Cell0Weight45Corner1Sound p hp) (minor310Cell0Weight45Corner2Sound p hp) (minor310Cell0Weight45Corner3Sound p hp)


private def minor310Cell0Weight46Corner0 : MinorBoxPowers := ⟨⟨(6038323069104,6042249712481),(6038323069104,6042249712481)⟩,⟨(6038323069104,6042249712481),(6038323069104,6042249712481)⟩,⟨(10712057344876,10713008132179),(10712057344876,10713008132179)⟩,⟨(6984848454761,6993935721644),(6984848454761,6993935721644)⟩,⟨(39814916580581,39828551582242),(39840721847352,39854372085579)⟩⟩
private theorem minor310Cell0Weight46Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1245150007/10000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (306731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (306731/300000:ℚ))
  have h0 : (((1245150007/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (306731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight46Corner1 : MinorBoxPowers := ⟨⟨(6038323069104,6042249712481),(6038323069104,6042249712481)⟩,⟨(15422802781429,15431427275454),(15422802781429,15431427275454)⟩,⟨(10712057344876,10713008132179),(10712057344876,10713008132179)⟩,⟨(9751892602123,9752780337307),(9751892602123,9752780337307)⟩,⟨(71003590645924,71038089844825),(71053580899129,71088116786204)⟩⟩
private theorem minor310Cell0Weight46Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1245150007/10000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (306731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (306731/300000:ℚ))
  have h0 : (((1245150007/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (306731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight46Corner2 : MinorBoxPowers := ⟨⟨(15422802781429,15431427275454),(15422802781429,15431427275454)⟩,⟨(6038323069104,6042249712481),(6038323069104,6042249712481)⟩,⟨(10712057344876,10713008132179),(10712057344876,10713008132179)⟩,⟨(9751892602123,9752780337307),(9751892602123,9752780337307)⟩,⟨(71003590645924,71038089844825),(71053580899129,71088116786204)⟩⟩
private theorem minor310Cell0Weight46Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1245150007/10000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (306731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (306731/300000:ℚ))
  have h0 : (((1245150007/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (306731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight46Corner3 : MinorBoxPowers := ⟨⟨(15422802781429,15431427275454),(15422802781429,15431427275454)⟩,⟨(15422802781429,15431427275454),(15422802781429,15431427275454)⟩,⟨(10712057344876,10713008132179),(10712057344876,10713008132179)⟩,⟨(13599885399774,13615099875007),(13599885399774,13615099875007)⟩,⟨(109078047607134,109142658244041),(109158189266442,109222867253685)⟩⟩
private theorem minor310Cell0Weight46Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (1245150007/10000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (306731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (306731/300000:ℚ))
  have h0 : (((1245150007/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (306731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight46 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(201931/300000:ℚ), (306731/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1245150007/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(201931/300000:ℚ), (306731/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight46Corner0Sound p hp) (minor310Cell0Weight46Corner1Sound p hp) (minor310Cell0Weight46Corner2Sound p hp) (minor310Cell0Weight46Corner3Sound p hp)


private theorem minor310Cell0Weight47First (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (143069/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (143069/300000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (143069/300000 : ℝ)
  have h2 : (⟨(143069/300000:ℚ), (143069/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (143069/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (251799751991/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (143069/300000:ℚ) (1004220277421,1007199007964)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(51807383166823/10000000000000:ℚ), (12979365447911/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (51807383166823,51917461791644)) (right:=powerIntervalFromScaled (17/10:ℚ) (51807383166823,51917461791644)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(51807383166823/10000000000000:ℚ), (6615582599951/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(11397624296701/2000000000000:ℚ), (3651801595173/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1004220277421/10000000000000:ℚ), (251799751991/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (143069/300000:ℚ) (1004220277421,1007199007964)) (right:=powerIntervalFromScaled (143069/300000:ℚ) (1004220277421,1007199007964)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2058651568713/5000000000000:ℚ), (826708945737/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(2642728837741/500000000000:ℚ), (27155761192671/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (2642728837741/500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell0Weight47Second (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((143069/300000 : ℝ)^p+(17/10 : ℝ)^p) (143069/300000 : ℝ) := by
  let v0 : ℝ := (143069/300000 : ℝ)
  have h0 : (⟨(143069/300000:ℚ), (143069/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (143069/300000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1004220277421/10000000000000:ℚ), (251799751991/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (143069/300000:ℚ) (1004220277421,1007199007964)) (right:=powerIntervalFromScaled (143069/300000:ℚ) (1004220277421,1007199007964)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(51807383166823/10000000000000:ℚ), (12979365447911/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (51807383166823,51917461791644)) (right:=powerIntervalFromScaled (17/10:ℚ) (51807383166823,51917461791644)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(13202900861061/2500000000000:ℚ), (6615582599951/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14523190947167/2500000000000:ℚ), (3651801595173/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2058651568713/5000000000000:ℚ), (826708945737/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(53959219059983/10000000000000:ℚ), (27155761192671/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (53959219059983/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell0Weight47Data : MinorBoxPowers := ⟨⟨(1004220277421,1007199007964),(1004220277421,1007199007964)⟩,⟨(1004220277421,1007199007964),(1004220277421,1007199007964)⟩,⟨(51807383166823,51917461791644),(51807383166823,51917461791644)⟩,⟨(1949668726336,1961252143052),(1949668726336,1961252143052)⟩,⟨(168283899658284,168401673995092),(168892993598670,169011345536854)⟩⟩

private theorem minor310Cell0Weight47 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (143069/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (143069/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(58272127/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (143069/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (143069/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell0Weight47First p hp y hy)
  have boundY : minorWeight p (143069/300000 : ℝ) y (17/10 : ℝ)≤minorWeight p (143069/300000 : ℝ) (143069/300000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (143069/300000 : ℝ) y,minorWeight_swap p (143069/300000 : ℝ) (143069/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(143069/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell0Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell0Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (143069/300000:ℚ)) (RatInterval.point_contains (143069/300000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell0Weight47Data.range (RatInterval.point (143069/300000:ℚ)) (RatInterval.point (143069/300000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((58272127/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell0Weight48First (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (143069/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (143069/300000 : ℝ)
  have h2 : (⟨(143069/300000:ℚ), (143069/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (143069/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(51807383166823/10000000000000:ℚ), (66339654801091/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (51807383166823,51917461791644)) (right:=powerIntervalFromScaled (23/10:ℚ) (132238005912546,132679309602182)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(51807383166823/10000000000000:ℚ), (16584913700273/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(11397624296701/2000000000000:ℚ), (36619489450203/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1004220277421/10000000000000:ℚ), (251799751991/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (143069/300000:ℚ) (1004220277421,1007199007964)) (right:=powerIntervalFromScaled (143069/300000:ℚ) (1004220277421,1007199007964)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2058651568713/5000000000000:ℚ), (826708945737/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(2642728837741/500000000000:ℚ), (71180327331693/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (2642728837741/500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell0Weight48Second (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((143069/300000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (143069/300000 : ℝ)
  have h0 : (⟨(143069/300000:ℚ), (143069/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (143069/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1004220277421/10000000000000:ℚ), (251799751991/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (143069/300000:ℚ) (1004220277421,1007199007964)) (right:=powerIntervalFromScaled (143069/300000:ℚ) (1004220277421,1007199007964)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1004220277421/10000000000000:ℚ), (503599503983/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1104642305163/10000000000000:ℚ), (222389540959/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(51807383166823/10000000000000:ℚ), (12979365447911/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (51807383166823,51917461791644)) (right:=powerIntervalFromScaled (17/10:ℚ) (51807383166823,51917461791644)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(106205135491987/5000000000000:ℚ), (213069263192907/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-3311947201371/156250000000:ℚ), (-211298323279179/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-211298323279179/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell0Weight48Data : MinorBoxPowers := ⟨⟨(1004220277421,1007199007964),(1004220277421,1007199007964)⟩,⟨(51807383166823,51917461791644),(51807383166823,51917461791644)⟩,⟨(0,2),(0,2)⟩,⟨(7932243215657,7938903611622),(7932243215657,7938903611622)⟩,⟨(163049775800358,163162609388809),(163635706217976,163749090847695)⟩⟩

private theorem minor310Cell0Weight48 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (143069/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (143069/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(60862577/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (143069/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell0Weight48First p hp y hy)
  have boundY : minorWeight p (143069/300000 : ℝ) y (0 : ℝ)≤minorWeight p (143069/300000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (143069/300000 : ℝ) y,minorWeight_swap p (143069/300000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(143069/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell0Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell0Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (143069/300000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell0Weight48Data.range (RatInterval.point (143069/300000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((60862577/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell0Weight49Corner0 : MinorBoxPowers := ⟨⟨(2987228725757,2991883490582),(2987228725757,2991883490582)⟩,⟨(2987228725757,2991883490582),(2987228725757,2991883490582)⟩,⟨(45208063565399,45296155695345),(45208063565399,45296155695345)⟩,⟨(4233868549153,4247073441482),(4233868549153,4247073441482)⟩,⟨(154701462697861,154806502731206),(155195614678351,155301112972721)⟩⟩
private theorem minor310Cell0Weight49Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (130615057/5000000000 : ℝ)≤minorWeight p (203269/300000 : ℝ) (203269/300000 : ℝ) (488069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (203269/300000:ℚ))
    (RatInterval.point_contains (203269/300000:ℚ)) (RatInterval.point_contains (488069/300000:ℚ))
  have h0 : (((130615057/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight49Corner0.range
    (RatInterval.point (203269/300000:ℚ)) (RatInterval.point (203269/300000:ℚ))
    (RatInterval.point (488069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight49Corner1 : MinorBoxPowers := ⟨⟨(2987228725757,2991883490582),(2987228725757,2991883490582)⟩,⟨(45208063565399,45296155695345),(45208063565399,45296155695345)⟩,⟨(45208063565399,45296155695345),(45208063565399,45296155695345)⟩,⟨(11131170928536,11135509460451),(11131170928536,11135509460451)⟩,⟨(424331043529674,424725348978609),(425710032459295,426105961932955)⟩⟩
private theorem minor310Cell0Weight49Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (130615057/5000000000 : ℝ)≤minorWeight p (203269/300000 : ℝ) (488069/300000 : ℝ) (488069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (203269/300000:ℚ))
    (RatInterval.point_contains (488069/300000:ℚ)) (RatInterval.point_contains (488069/300000:ℚ))
  have h0 : (((130615057/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight49Corner1.range
    (RatInterval.point (203269/300000:ℚ)) (RatInterval.point (488069/300000:ℚ))
    (RatInterval.point (488069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight49Corner2 : MinorBoxPowers := ⟨⟨(45208063565399,45296155695345),(45208063565399,45296155695345)⟩,⟨(2987228725757,2991883490582),(2987228725757,2991883490582)⟩,⟨(45208063565399,45296155695345),(45208063565399,45296155695345)⟩,⟨(11131170928536,11135509460451),(11131170928536,11135509460451)⟩,⟨(424331043529674,424725348978609),(425710032459295,426105961932955)⟩⟩
private theorem minor310Cell0Weight49Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (130615057/5000000000 : ℝ)≤minorWeight p (488069/300000 : ℝ) (203269/300000 : ℝ) (488069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (488069/300000:ℚ))
    (RatInterval.point_contains (203269/300000:ℚ)) (RatInterval.point_contains (488069/300000:ℚ))
  have h0 : (((130615057/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight49Corner2.range
    (RatInterval.point (488069/300000:ℚ)) (RatInterval.point (203269/300000:ℚ))
    (RatInterval.point (488069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight49Corner3 : MinorBoxPowers := ⟨⟨(45208063565399,45296155695345),(45208063565399,45296155695345)⟩,⟨(45208063565399,45296155695345),(45208063565399,45296155695345)⟩,⟨(45208063565399,45296155695345),(45208063565399,45296155695345)⟩,⟨(29173728203089,29287534439049),(29173728203089,29287534439049)⟩,⟨(793239382544664,794099598862810),(795833882135100,796697556734449)⟩⟩
private theorem minor310Cell0Weight49Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (130615057/5000000000 : ℝ)≤minorWeight p (488069/300000 : ℝ) (488069/300000 : ℝ) (488069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (488069/300000:ℚ))
    (RatInterval.point_contains (488069/300000:ℚ)) (RatInterval.point_contains (488069/300000:ℚ))
  have h0 : (((130615057/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight49Corner3.range
    (RatInterval.point (488069/300000:ℚ)) (RatInterval.point (488069/300000:ℚ))
    (RatInterval.point (488069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight49 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(203269/300000:ℚ), (488069/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(203269/300000:ℚ), (488069/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(203269/300000:ℚ), (488069/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (130615057/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(203269/300000:ℚ), (488069/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight49Corner0Sound p hp) (minor310Cell0Weight49Corner1Sound p hp) (minor310Cell0Weight49Corner2Sound p hp) (minor310Cell0Weight49Corner3Sound p hp)


private def minor310Cell0Weight50Corner0 : MinorBoxPowers := ⟨⟨(2707488053217,2712050534721),(2707488053217,2712050534721)⟩,⟨(5713665610287,5717788330918),(5713665610287,5717788330918)⟩,⟨(16055002170752,16064812916600),(16055002170752,16064812916600)⟩,⟨(5148998376717,5161396674721),(5148998376717,5161396674721)⟩,⟨(44883362353439,44900066383991),(44940270121831,44957009448509)⟩⟩
private theorem minor310Cell0Weight50Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (915908169/10000000000 : ℝ)≤minorWeight p (196931/300000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (196931/300000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((915908169/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight50Corner0.range
    (RatInterval.point (196931/300000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight50Corner1 : MinorBoxPowers := ⟨⟨(2707488053217,2712050534721),(2707488053217,2712050534721)⟩,⟨(16055002170752,16064812916600),(16055002170752,16064812916600)⟩,⟨(16055002170752,16064812916600),(16055002170752,16064812916600)⟩,⟨(7437118605549,7445101665083),(7437118605549,7445101665083)⟩,⟨(81062798962697,81104848718070),(81157269321140,81199391518538)⟩⟩
private theorem minor310Cell0Weight50Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (915908169/10000000000 : ℝ)≤minorWeight p (196931/300000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (196931/300000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((915908169/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight50Corner1.range
    (RatInterval.point (196931/300000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight50Corner2 : MinorBoxPowers := ⟨⟨(11262688891321,11264417088072),(11262688891321,11264417088072)⟩,⟨(5713665610287,5717788330918),(5713665610287,5717788330918)⟩,⟨(16055002170752,16064812916600),(16055002170752,16064812916600)⟩,⟨(8549350369043,8554206595266),(8549350369043,8554206595266)⟩,⟨(74209107153335,74245976302702),(74268138142873,74305051262580)⟩⟩
private theorem minor310Cell0Weight50Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (915908169/10000000000 : ℝ)≤minorWeight p (311731/300000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (311731/300000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((915908169/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight50Corner2.range
    (RatInterval.point (311731/300000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight50Corner3 : MinorBoxPowers := ⟨⟨(11262688891321,11264417088072),(11262688891321,11264417088072)⟩,⟨(16055002170752,16064812916600),(16055002170752,16064812916600)⟩,⟨(16055002170752,16064812916600),(16055002170752,16064812916600)⟩,⟨(12339089936215,12348524517408),(12339089936215,12348524517408)⟩,⟨(117186911043007,117258408528735),(117283687185259,117355267723084)⟩⟩
private theorem minor310Cell0Weight50Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (915908169/10000000000 : ℝ)≤minorWeight p (311731/300000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (311731/300000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((915908169/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight50Corner3.range
    (RatInterval.point (311731/300000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight50 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(196931/300000:ℚ), (311731/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (915908169/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight50Corner0Sound p hp) (minor310Cell0Weight50Corner1Sound p hp) (minor310Cell0Weight50Corner2Sound p hp) (minor310Cell0Weight50Corner3Sound p hp)


private def minor310Cell0Weight51Corner0 : MinorBoxPowers := ⟨⟨(5713665610287,5717788330918),(5713665610287,5717788330918)⟩,⟨(5713665610287,5717788330918),(5713665610287,5717788330918)⟩,⟨(11262688891321,11264417088072),(11262688891321,11264417088072)⟩,⟨(6715583259990,6725278073857),(6715583259990,6725278073857)⟩,⟨(39526131961105,39539596735138),(39555279999861,39568761931887)⟩⟩
private theorem minor310Cell0Weight51Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (149047419/1250000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (311731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (311731/300000:ℚ))
  have h0 : (((149047419/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (311731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight51Corner1 : MinorBoxPowers := ⟨⟨(5713665610287,5717788330918),(5713665610287,5717788330918)⟩,⟨(16055002170752,16064812916600),(16055002170752,16064812916600)⟩,⟨(11262688891321,11264417088072),(11262688891321,11264417088072)⟩,⟨(9699865013713,9700936033661),(9699865013713,9700936033661)⟩,⟨(74209107153335,74245976302702),(74268138142873,74305051262580)⟩⟩
private theorem minor310Cell0Weight51Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (149047419/1250000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (311731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (311731/300000:ℚ))
  have h0 : (((149047419/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (311731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight51Corner2 : MinorBoxPowers := ⟨⟨(16055002170752,16064812916600),(16055002170752,16064812916600)⟩,⟨(5713665610287,5717788330918),(5713665610287,5717788330918)⟩,⟨(11262688891321,11264417088072),(11262688891321,11264417088072)⟩,⟨(9699865013713,9700936033661),(9699865013713,9700936033661)⟩,⟨(74209107153335,74245976302702),(74268138142873,74305051262580)⟩⟩
private theorem minor310Cell0Weight51Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (149047419/1250000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (311731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (311731/300000:ℚ))
  have h0 : (((149047419/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (311731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight51Corner3 : MinorBoxPowers := ⟨⟨(16055002170752,16064812916600),(16055002170752,16064812916600)⟩,⟨(16055002170752,16064812916600),(16055002170752,16064812916600)⟩,⟨(11262688891321,11264417088072),(11262688891321,11264417088072)⟩,⟨(13993199819497,14010306721209),(13993199819497,14010306721209)⟩,⟨(117186911043007,117258408528735),(117283687185259,117355267723084)⟩⟩
private theorem minor310Cell0Weight51Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (149047419/1250000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (311731/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (311731/300000:ℚ))
  have h0 : (((149047419/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (311731/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight51 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(196931/300000:ℚ), (311731/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (149047419/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(196931/300000:ℚ), (311731/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight51Corner0Sound p hp) (minor310Cell0Weight51Corner1Sound p hp) (minor310Cell0Weight51Corner2Sound p hp) (minor310Cell0Weight51Corner3Sound p hp)


private theorem minor310Cell0Weight52First (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (152569/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (152569/300000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (152569/300000 : ℝ)
  have h2 : (⟨(152569/300000:ℚ), (152569/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (152569/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (614666640859/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (152569/300000:ℚ) (1226012842952,1229333281718)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1532043449369/312500000000:ℚ), (12281514777261/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49025390379808,49126059109044)) (right:=powerIntervalFromScaled (167/100:ℚ) (49025390379808,49126059109044)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1532043449369/312500000000:ℚ), (25177696195381/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(13481982354447/2500000000000:ℚ), (27796176599701/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(153251605369/1250000000000:ℚ), (614666640859/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (152569/300000:ℚ) (1226012842952,1229333281718)) (right:=powerIntervalFromScaled (152569/300000:ℚ) (1226012842952,1229333281718)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5026652656103/10000000000000:ℚ), (5045183788171/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(48882745629617/10000000000000:ℚ), (50565700543299/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (48882745629617/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell0Weight52Second (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((152569/300000 : ℝ)^p+(167/100 : ℝ)^p) (152569/300000 : ℝ) := by
  let v0 : ℝ := (152569/300000 : ℝ)
  have h0 : (⟨(152569/300000:ℚ), (152569/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (152569/300000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(153251605369/1250000000000:ℚ), (614666640859/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (152569/300000:ℚ) (1226012842952,1229333281718)) (right:=powerIntervalFromScaled (152569/300000:ℚ) (1226012842952,1229333281718)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(1532043449369/312500000000:ℚ), (12281514777261/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49025390379808,49126059109044)) (right:=powerIntervalFromScaled (167/100:ℚ) (49025390379808,49126059109044)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1256285080569/250000000000:ℚ), (25177696195381/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(13819135886259/2500000000000:ℚ), (27796176599701/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(5026652656103/10000000000000:ℚ), (5045183788171/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(10046271951373/2000000000000:ℚ), (50565700543299/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (10046271951373/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell0Weight52Data : MinorBoxPowers := ⟨⟨(1226012842952,1229333281718),(1226012842952,1229333281718)⟩,⟨(1226012842952,1229333281718),(1226012842952,1229333281718)⟩,⟨(49025390379808,49126059109044),(49025390379808,49126059109044)⟩,⟨(2247035115016,2259222990756),(2247035115016,2259222990756)⟩,⟨(156199518749874,156305949233884),(156746093635049,156853032322621)⟩⟩

private theorem minor310Cell0Weight52 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (152569/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (152569/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(144637001/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (152569/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (152569/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell0Weight52First p hp y hy)
  have boundY : minorWeight p (152569/300000 : ℝ) y (167/100 : ℝ)≤minorWeight p (152569/300000 : ℝ) (152569/300000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (152569/300000 : ℝ) y,minorWeight_swap p (152569/300000 : ℝ) (152569/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(152569/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell0Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell0Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (152569/300000:ℚ)) (RatInterval.point_contains (152569/300000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell0Weight52Data.range (RatInterval.point (152569/300000:ℚ)) (RatInterval.point (152569/300000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((144637001/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell0Weight53First (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (152569/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (152569/300000 : ℝ)
  have h2 : (⟨(152569/300000:ℚ), (152569/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (152569/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1532043449369/312500000000:ℚ), (138125155153543/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49025390379808,49126059109044)) (right:=powerIntervalFromScaled (233/100:ℚ) (137658602140610,138125155153543)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1532043449369/312500000000:ℚ), (27625031030709/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(13481982354447/2500000000000:ℚ), (76245085644757/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(153251605369/1250000000000:ℚ), (614666640859/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (152569/300000:ℚ) (1226012842952,1229333281718)) (right:=powerIntervalFromScaled (152569/300000:ℚ) (1226012842952,1229333281718)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5026652656103/10000000000000:ℚ), (5045183788171/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(48882745629617/10000000000000:ℚ), (147463518633411/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (48882745629617/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell0Weight53Second (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((152569/300000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (152569/300000 : ℝ)
  have h0 : (⟨(152569/300000:ℚ), (152569/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (152569/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(153251605369/1250000000000:ℚ), (614666640859/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (152569/300000:ℚ) (1226012842952,1229333281718)) (right:=powerIntervalFromScaled (152569/300000:ℚ) (1226012842952,1229333281718)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(153251605369/1250000000000:ℚ), (30733332043/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1348614127247/10000000000000:ℚ), (1357183943019/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1532043449369/312500000000:ℚ), (12281514777261/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49025390379808,49126059109044)) (right:=powerIntervalFromScaled (167/100:ℚ) (49025390379808,49126059109044)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(50251025139303/2500000000000:ℚ), (201613346583517/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-20026473245627/1000000000000:ℚ), (-199646916614193/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-199646916614193/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell0Weight53Data : MinorBoxPowers := ⟨⟨(1226012842952,1229333281718),(1226012842952,1229333281718)⟩,⟨(49025390379808,49126059109044),(49025390379808,49126059109044)⟩,⟨(0,2),(0,2)⟩,⟨(8349950747733,8355408117506),(8349950747733,8355408117506)⟩,⟨(150009771811434,150110480602850),(150530852935087,150632040998208)⟩⟩

private theorem minor310Cell0Weight53 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (152569/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (152569/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(556990923/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (152569/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell0Weight53First p hp y hy)
  have boundY : minorWeight p (152569/300000 : ℝ) y (0 : ℝ)≤minorWeight p (152569/300000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (152569/300000 : ℝ) y,minorWeight_swap p (152569/300000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(152569/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell0Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell0Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (152569/300000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell0Weight53Data.range (RatInterval.point (152569/300000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((556990923/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell0Weight54Corner0 : MinorBoxPowers := ⟨⟨(2393703499330,2398117850331),(2393703499330,2398117850331)⟩,⟨(2393703499330,2398117850331),(2393703499330,2398117850331)⟩,⟨(49350399394197,49452157116149),(49350399394197,49452157116149)⟩,⟨(3616660792401,3630012430407),(3616660792401,3630012430407)⟩,⟨(169976230909849,170095611422653),(170559046704591,170678981332154)⟩⟩
private theorem minor310Cell0Weight54Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (52974607/2500000000 : ℝ)≤minorWeight p (189269/300000 : ℝ) (189269/300000 : ℝ) (502069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (189269/300000:ℚ))
    (RatInterval.point_contains (189269/300000:ℚ)) (RatInterval.point_contains (502069/300000:ℚ))
  have h0 : (((52974607/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight54Corner0.range
    (RatInterval.point (189269/300000:ℚ)) (RatInterval.point (189269/300000:ℚ))
    (RatInterval.point (502069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight54Corner1 : MinorBoxPowers := ⟨⟨(2393703499330,2398117850331),(2393703499330,2398117850331)⟩,⟨(49350399394197,49452157116149),(49350399394197,49452157116149)⟩,⟨(49350399394197,49452157116149),(49350399394197,49452157116149)⟩,⟨(10615988111655,10618295934105),(10615988111655,10618295934105)⟩,⟨(484562073845230,485028302376067),(486235022594167,486703276480698)⟩⟩
private theorem minor310Cell0Weight54Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (52974607/2500000000 : ℝ)≤minorWeight p (189269/300000 : ℝ) (502069/300000 : ℝ) (502069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (189269/300000:ℚ))
    (RatInterval.point_contains (502069/300000:ℚ)) (RatInterval.point_contains (502069/300000:ℚ))
  have h0 : (((52974607/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight54Corner1.range
    (RatInterval.point (189269/300000:ℚ)) (RatInterval.point (502069/300000:ℚ))
    (RatInterval.point (502069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight54Corner2 : MinorBoxPowers := ⟨⟨(49350399394197,49452157116149),(49350399394197,49452157116149)⟩,⟨(2393703499330,2398117850331),(2393703499330,2398117850331)⟩,⟨(49350399394197,49452157116149),(49350399394197,49452157116149)⟩,⟨(10615988111655,10618295934105),(10615988111655,10618295934105)⟩,⟨(484562073845230,485028302376067),(486235022594167,486703276480698)⟩⟩
private theorem minor310Cell0Weight54Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (52974607/2500000000 : ℝ)≤minorWeight p (502069/300000 : ℝ) (189269/300000 : ℝ) (502069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (502069/300000:ℚ))
    (RatInterval.point_contains (189269/300000:ℚ)) (RatInterval.point_contains (502069/300000:ℚ))
  have h0 : (((52974607/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight54Corner2.range
    (RatInterval.point (502069/300000:ℚ)) (RatInterval.point (189269/300000:ℚ))
    (RatInterval.point (502069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight54Corner3 : MinorBoxPowers := ⟨⟨(49350399394197,49452157116149),(49350399394197,49452157116149)⟩,⟨(49350399394197,49452157116149),(49350399394197,49452157116149)⟩,⟨(49350399394197,49452157116149),(49350399394197,49452157116149)⟩,⟨(31046506244123,31174670508515),(31046506244123,31174670508515)⟩,⟨(918907124321026,919937144947694),(922087607557292,923121983681229)⟩⟩
private theorem minor310Cell0Weight54Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (52974607/2500000000 : ℝ)≤minorWeight p (502069/300000 : ℝ) (502069/300000 : ℝ) (502069/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (502069/300000:ℚ))
    (RatInterval.point_contains (502069/300000:ℚ)) (RatInterval.point_contains (502069/300000:ℚ))
  have h0 : (((52974607/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight54Corner3.range
    (RatInterval.point (502069/300000:ℚ)) (RatInterval.point (502069/300000:ℚ))
    (RatInterval.point (502069/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight54 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(189269/300000:ℚ), (502069/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(189269/300000:ℚ), (502069/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(189269/300000:ℚ), (502069/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (52974607/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(189269/300000:ℚ), (502069/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight54Corner0Sound p hp) (minor310Cell0Weight54Corner1Sound p hp) (minor310Cell0Weight54Corner2Sound p hp) (minor310Cell0Weight54Corner3Sound p hp)


private def minor310Cell0Weight55Corner0 : MinorBoxPowers := ⟨⟨(2499758746819,2504228773080),(2499758746819,2504228773080)⟩,⟨(5401050000444,5405339076335),(5401050000444,5405339076335)⟩,⟨(16704528532513,16715591556933),(16704528532513,16715591556933)⟩,⟨(4905698428601,4918373389536),(4905698428601,4918373389536)⟩,⟨(45281432127196,45298383427997),(45342639142723,45359628540840)⟩⟩
private theorem minor310Cell0Weight55Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (857299863/10000000000 : ℝ)≤minorWeight p (63977/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (63977/100000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((857299863/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight55Corner0.range
    (RatInterval.point (63977/100000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight55Corner1 : MinorBoxPowers := ⟨⟨(2499758746819,2504228773080),(2499758746819,2504228773080)⟩,⟨(16704528532513,16715591556933),(16704528532513,16715591556933)⟩,⟨(16704528532513,16715591556933),(16704528532513,16715591556933)⟩,⟨(7331757465013,7340006872094),(7331757465013,7340006872094)⟩,⟨(85369953141750,85415332988435),(85476042564920,85521505126550)⟩⟩
private theorem minor310Cell0Weight55Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (857299863/10000000000 : ℝ)≤minorWeight p (63977/100000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (63977/100000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((857299863/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight55Corner1.range
    (RatInterval.point (63977/100000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight55Corner2 : MinorBoxPowers := ⟨⟨(11832183149327,11834751975429),(11832183149327,11834751975429)⟩,⟨(5401050000444,5405339076335),(5401050000444,5405339076335)⟩,⟨(16704528532513,16715591556933),(16704528532513,16715591556933)⟩,⟨(8528467901878,8533387878275),(8528467901878,8533387878275)⟩,⟨(77656580603477,77696036887329),(77725378449214,77764886753988)⟩⟩
private theorem minor310Cell0Weight55Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (857299863/10000000000 : ℝ)≤minorWeight p (105577/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (105577/100000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((857299863/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight55Corner2.range
    (RatInterval.point (105577/100000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight55Corner3 : MinorBoxPowers := ⟨⟨(11832183149327,11834751975429),(11832183149327,11834751975429)⟩,⟨(16704528532513,16715591556933),(16704528532513,16715591556933)⟩,⟨(16704528532513,16715591556933),(16704528532513,16715591556933)⟩,⟨(12734926917511,12746127613588),(12734926917511,12746127613588)⟩,⟨(125778456581916,125857402621500),(125893642800825,125972689714480)⟩⟩
private theorem minor310Cell0Weight55Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (857299863/10000000000 : ℝ)≤minorWeight p (105577/100000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (105577/100000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((857299863/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight55Corner3.range
    (RatInterval.point (105577/100000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight55 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(63977/100000:ℚ), (105577/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (857299863/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight55Corner0Sound p hp) (minor310Cell0Weight55Corner1Sound p hp) (minor310Cell0Weight55Corner2Sound p hp) (minor310Cell0Weight55Corner3Sound p hp)


private def minor310Cell0Weight56Corner0 : MinorBoxPowers := ⟨⟨(5401050000444,5405339076335),(5401050000444,5405339076335)⟩,⟨(5401050000444,5405339076335),(5401050000444,5405339076335)⟩,⟨(11832183149327,11834751975429),(11832183149327,11834751975429)⟩,⟨(6452098458456,6462349993980),(6452098458456,6462349993980)⟩,⟨(39363400026873,39376769106806),(39395923512401,39409311704371)⟩⟩
private theorem minor310Cell0Weight56Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (285630133/2500000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (105577/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (105577/100000:ℚ))
  have h0 : (((285630133/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (105577/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight56Corner1 : MinorBoxPowers := ⟨⟨(5401050000444,5405339076335),(5401050000444,5405339076335)⟩,⟨(16704528532513,16715591556933),(16704528532513,16715591556933)⟩,⟨(11832183149327,11834751975429),(11832183149327,11834751975429)⟩,⟨(9642912569184,9644183068045),(9642912569184,9644183068045)⟩,⟨(77656580603477,77696036887329),(77725378449214,77764886753988)⟩⟩
private theorem minor310Cell0Weight56Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (285630133/2500000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (105577/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (105577/100000:ℚ))
  have h0 : (((285630133/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (105577/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight56Corner2 : MinorBoxPowers := ⟨⟨(16704528532513,16715591556933),(16704528532513,16715591556933)⟩,⟨(5401050000444,5405339076335),(5401050000444,5405339076335)⟩,⟨(11832183149327,11834751975429),(11832183149327,11834751975429)⟩,⟨(9642912569184,9644183068045),(9642912569184,9644183068045)⟩,⟨(77656580603477,77696036887329),(77725378449214,77764886753988)⟩⟩
private theorem minor310Cell0Weight56Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (285630133/2500000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (105577/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (105577/100000:ℚ))
  have h0 : (((285630133/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (105577/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight56Corner3 : MinorBoxPowers := ⟨⟨(16704528532513,16715591556933),(16704528532513,16715591556933)⟩,⟨(16704528532513,16715591556933),(16704528532513,16715591556933)⟩,⟨(11832183149327,11834751975429),(11832183149327,11834751975429)⟩,⟨(14392638457621,14411708596151),(14392638457621,14411708596151)⟩,⟨(125778456581916,125857402621500),(125893642800825,125972689714480)⟩⟩
private theorem minor310Cell0Weight56Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (285630133/2500000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (105577/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (105577/100000:ℚ))
  have h0 : (((285630133/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (105577/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight56 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(63977/100000:ℚ), (105577/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (285630133/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(63977/100000:ℚ), (105577/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight56Corner0Sound p hp) (minor310Cell0Weight56Corner1Sound p hp) (minor310Cell0Weight56Corner2Sound p hp) (minor310Cell0Weight56Corner3Sound p hp)


private theorem minor310Cell0Weight57First (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (54023/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (54023/100000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (54023/100000 : ℝ)
  have h2 : (⟨(54023/100000:ℚ), (54023/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (54023/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (370624369253/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (54023/100000:ℚ) (1478850517769,1482497477012)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(46346391824193/10000000000000:ℚ), (580477402053/125000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46346391824193,46438192164240)) (right:=powerIntervalFromScaled (41/25:ℚ) (46346391824193,46438192164240)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(46346391824193/10000000000000:ℚ), (11980172410313/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(12745257751653/2500000000000:ℚ), (52904441363943/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1478850517769/10000000000000:ℚ), (370624369253/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (54023/100000:ℚ) (1478850517769,1482497477012)) (right:=powerIntervalFromScaled (54023/100000:ℚ) (1478850517769,1482497477012)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1515821780713/2500000000000:ℚ), (3042084822829/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(22448430680477/5000000000000:ℚ), (46841154241091/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (22448430680477/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell0Weight57Second (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((54023/100000 : ℝ)^p+(41/25 : ℝ)^p) (54023/100000 : ℝ) := by
  let v0 : ℝ := (54023/100000 : ℝ)
  have h0 : (⟨(54023/100000:ℚ), (54023/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (54023/100000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1478850517769/10000000000000:ℚ), (370624369253/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (54023/100000:ℚ) (1478850517769,1482497477012)) (right:=powerIntervalFromScaled (54023/100000:ℚ) (1478850517769,1482497477012)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(46346391824193/10000000000000:ℚ), (580477402053/125000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46346391824193,46438192164240)) (right:=powerIntervalFromScaled (41/25:ℚ) (46346391824193,46438192164240)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(23912621170981/5000000000000:ℚ), (11980172410313/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(26303883288079/5000000000000:ℚ), (52904441363943/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1515821780713/2500000000000:ℚ), (3042084822829/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(93047193861/20000000000:ℚ), (46841154241091/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (93047193861/20000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell0Weight57Data : MinorBoxPowers := ⟨⟨(1478850517769,1482497477012),(1478850517769,1482497477012)⟩,⟨(1478850517769,1482497477012),(1478850517769,1482497477012)⟩,⟨(46346391824193,46438192164240),(46346391824193,46438192164240)⟩,⟨(2567637823367,2580317423685),(2567637823367,2580317423685)⟩,⟨(145296552244837,145392946575936),(145786734927018,145883576222958)⟩⟩

private theorem minor310Cell0Weight57 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (54023/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (54023/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(88794861/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (54023/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (54023/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell0Weight57First p hp y hy)
  have boundY : minorWeight p (54023/100000 : ℝ) y (41/25 : ℝ)≤minorWeight p (54023/100000 : ℝ) (54023/100000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (54023/100000 : ℝ) y,minorWeight_swap p (54023/100000 : ℝ) (54023/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(54023/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell0Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell0Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (54023/100000:ℚ)) (RatInterval.point_contains (54023/100000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell0Weight57Data.range (RatInterval.point (54023/100000:ℚ)) (RatInterval.point (54023/100000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((88794861/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell0Weight58First (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (54023/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (54023/100000 : ℝ)
  have h2 : (⟨(54023/100000:ℚ), (54023/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (54023/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(46346391824193/10000000000000:ℚ), (7186027279841/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46346391824193,46438192164240)) (right:=powerIntervalFromScaled (59/25:ℚ) (143227763082634,143720545596820)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(46346391824193/10000000000000:ℚ), (71860272798411/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(12745257751653/2500000000000:ℚ), (39666870584723/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1478850517769/10000000000000:ℚ), (370624369253/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (54023/100000:ℚ) (1478850517769,1482497477012)) (right:=powerIntervalFromScaled (54023/100000:ℚ) (1478850517769,1482497477012)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1515821780713/2500000000000:ℚ), (3042084822829/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(22448430680477/5000000000000:ℚ), (3815104880401/250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (22448430680477/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell0Weight58Second (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((54023/100000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (54023/100000 : ℝ)
  have h0 : (⟨(54023/100000:ℚ), (54023/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (54023/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(11/10:ℚ), (138/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(41/10:ℚ), (513/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1478850517769/10000000000000:ℚ), (370624369253/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (54023/100000:ℚ) (1478850517769,1482497477012)) (right:=powerIntervalFromScaled (54023/100000:ℚ) (1478850517769,1482497477012)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1478850517769/10000000000000:ℚ), (741248738507/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(325347113909/2000000000000:ℚ), (51146162957/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(46346391824193/10000000000000:ℚ), (580477402053/125000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46346391824193,46438192164240)) (right:=powerIntervalFromScaled (41/25:ℚ) (46346391824193,46438192164240)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(190020206479191/10000000000000:ℚ), (190582340642041/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-11809725317031/625000000000:ℚ), (-188383529264567/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-188383529264567/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell0Weight58Data : MinorBoxPowers := ⟨⟨(1478850517769,1482497477012),(1478850517769,1482497477012)⟩,⟨(46346391824193,46438192164240),(46346391824193,46438192164240)⟩,⟨(0,2),(0,2)⟩,⟨(8748920909779,8753158655403),(8748920909779,8753158655403)⟩,⟨(138060711543856,138150556471459),(138523211434752,138613472223466)⟩⟩

private theorem minor310Cell0Weight58 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (54023/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (54023/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(126801587/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (54023/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell0Weight58First p hp y hy)
  have boundY : minorWeight p (54023/100000 : ℝ) y (0 : ℝ)≤minorWeight p (54023/100000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (54023/100000 : ℝ) y,minorWeight_swap p (54023/100000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(54023/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell0Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell0Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (54023/100000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell0Weight58Data.range (RatInterval.point (54023/100000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((126801587/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell0Weight59Corner0 : MinorBoxPowers := ⟨⟨(1885715987168,1889774339733),(1885715987168,1889774339733)⟩,⟨(1885715987168,1889774339733),(1885715987168,1889774339733)⟩,⟨(53742541883410,53859280777251),(53742541883410,53859280777251)⟩,⟨(3052229248944,3065381125339),(3052229248944,3065381125339)⟩,⟨(188130220995430,188267086132671),(188815794469145,188953328693909)⟩⟩
private theorem minor310Cell0Weight59Corner0Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (161533499/10000000000 : ℝ)≤minorWeight p (58423/100000 : ℝ) (58423/100000 : ℝ) (172023/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (58423/100000:ℚ))
    (RatInterval.point_contains (58423/100000:ℚ)) (RatInterval.point_contains (172023/100000:ℚ))
  have h0 : (((161533499/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight59Corner0.range
    (RatInterval.point (58423/100000:ℚ)) (RatInterval.point (58423/100000:ℚ))
    (RatInterval.point (172023/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight59Corner1 : MinorBoxPowers := ⟨⟨(1885715987168,1889774339733),(1885715987168,1889774339733)⟩,⟨(53742541883410,53859280777251),(53742541883410,53859280777251)⟩,⟨(53742541883410,53859280777251),(53742541883410,53859280777251)⟩,⟨(10055123486105,10055324488617),(10055123486105,10055324488617)⟩,⟨(552934000139883,553484118129967),(554949870217463,555502494790106)⟩⟩
private theorem minor310Cell0Weight59Corner1Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (161533499/10000000000 : ℝ)≤minorWeight p (58423/100000 : ℝ) (172023/100000 : ℝ) (172023/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (58423/100000:ℚ))
    (RatInterval.point_contains (172023/100000:ℚ)) (RatInterval.point_contains (172023/100000:ℚ))
  have h0 : (((161533499/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight59Corner1.range
    (RatInterval.point (58423/100000:ℚ)) (RatInterval.point (172023/100000:ℚ))
    (RatInterval.point (172023/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight59Corner2 : MinorBoxPowers := ⟨⟨(53742541883410,53859280777251),(53742541883410,53859280777251)⟩,⟨(1885715987168,1889774339733),(1885715987168,1889774339733)⟩,⟨(53742541883410,53859280777251),(53742541883410,53859280777251)⟩,⟨(10055123486105,10055324488617),(10055123486105,10055324488617)⟩,⟨(552934000139883,553484118129967),(554949870217463,555502494790106)⟩⟩
private theorem minor310Cell0Weight59Corner2Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (161533499/10000000000 : ℝ)≤minorWeight p (172023/100000 : ℝ) (58423/100000 : ℝ) (172023/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (172023/100000:ℚ))
    (RatInterval.point_contains (58423/100000:ℚ)) (RatInterval.point_contains (172023/100000:ℚ))
  have h0 : (((161533499/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight59Corner2.range
    (RatInterval.point (172023/100000:ℚ)) (RatInterval.point (58423/100000:ℚ))
    (RatInterval.point (172023/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell0Weight59Corner3 : MinorBoxPowers := ⟨⟨(53742541883410,53859280777251),(53742541883410,53859280777251)⟩,⟨(53742541883410,53859280777251),(53742541883410,53859280777251)⟩,⟨(53742541883410,53859280777251),(53742541883410,53859280777251)⟩,⟨(32983013917953,33126460145905),(32983013917953,33126460145905)⟩,⟨(1060186615650763,1061412616986779),(1064052427148999,1065283859792135)⟩⟩
private theorem minor310Cell0Weight59Corner3Sound (p : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p) :
    (161533499/10000000000 : ℝ)≤minorWeight p (172023/100000 : ℝ) (172023/100000 : ℝ) (172023/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell0Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (172023/100000:ℚ))
    (RatInterval.point_contains (172023/100000:ℚ)) (RatInterval.point_contains (172023/100000:ℚ))
  have h0 : (((161533499/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell0Weight59Corner3.range
    (RatInterval.point (172023/100000:ℚ)) (RatInterval.point (172023/100000:ℚ))
    (RatInterval.point (172023/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell0Weight59 (p x y z : ℝ) (hp : (⟨(31/10:ℚ), (388/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(58423/100000:ℚ), (172023/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(58423/100000:ℚ), (172023/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(58423/100000:ℚ), (172023/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (161533499/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(31/10 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(58423/100000:ℚ), (172023/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell0Weight59Corner0Sound p hp) (minor310Cell0Weight59Corner1Sound p hp) (minor310Cell0Weight59Corner2Sound p hp) (minor310Cell0Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((246931/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((261731/300000 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (801021341/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((246931/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((261731/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1893174423/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((33769/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((57569/300000 : ℚ) : ℝ))) (hy : (((33769/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((57569/300000 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(1554157/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((33769/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((57569/300000 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((33769/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((57569/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(33769/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(25198333/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((329269/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((362069/300000 : ℚ) : ℝ))) (hy : (((329269/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((362069/300000 : ℚ) : ℝ))) (hz : (((329269/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((362069/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (449547529/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((241931/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((266731/300000 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1532179829/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((241931/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((266731/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1801922331/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((24269/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((67069/300000 : ℚ) : ℝ))) (hy : (((24269/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((67069/300000 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(11757873/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((24269/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((67069/300000 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((24269/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((67069/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(24269/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(126888781/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((315269/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((376069/300000 : ℚ) : ℝ))) (hy : (((315269/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((376069/300000 : ℚ) : ℝ))) (hz : (((315269/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((376069/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (100266357/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((78977/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((90577/100000 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (146051453/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((78977/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((90577/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1716374243/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((4923/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((25523/100000 : ℚ) : ℝ))) (hy : (((4923/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((25523/100000 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(17023721/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((4923/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((25523/100000 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((4923/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((25523/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(4923/100000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(15630299/1000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((100423/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((130023/100000 : ℚ) : ℝ))) (hy : (((100423/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((130023/100000 : ℚ) : ℝ))) (hz : (((100423/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((130023/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (718615411/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((231931/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((276731/300000 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (13874073/100000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((231931/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((276731/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (818048031/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((5269/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((86069/300000 : ℚ) : ℝ))) (hy : (((5269/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((86069/300000 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(23829699/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((5269/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((86069/300000 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((5269/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((86069/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(5269/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(94686711/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((287269/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((404069/300000 : ℚ) : ℝ))) (hy : (((287269/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((404069/300000 : ℚ) : ℝ))) (hz : (((287269/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((404069/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (10098381/156250000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((226931/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((281731/300000 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (10273777/78125000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((226931/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((281731/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1560692347/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((95569/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((95569/300000 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(2029707/625000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((95569/300000 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((95569/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(113235477/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((273269/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((418069/300000 : ℚ) : ℝ))) (hy : (((273269/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((418069/300000 : ℚ) : ℝ))) (hz : (((273269/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((418069/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (583359249/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((73977/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((95577/100000 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1243844731/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((73977/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((95577/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (744901197/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((35023/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((35023/100000 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(8660049/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((35023/100000 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((35023/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(33499249/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((86423/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((144023/100000 : ℚ) : ℝ))) (hy : (((86423/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((144023/100000 : ℚ) : ℝ))) (hz : (((86423/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((144023/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (504972123/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((216931/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((291731/300000 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (293542729/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((216931/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((291731/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1423096763/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((114569/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((114569/300000 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(56684827/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((114569/300000 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((114569/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(314361423/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((245269/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((446069/300000 : ℚ) : ℝ))) (hy : (((245269/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((446069/300000 : ℚ) : ℝ))) (hz : (((245269/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((446069/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (432636551/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((211931/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((296731/300000 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (276580533/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((211931/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((296731/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1360274183/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((124069/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((124069/300000 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(73048113/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((124069/300000 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((124069/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(366008293/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((231269/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((460069/300000 : ℚ) : ℝ))) (hy : (((231269/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((460069/300000 : ℚ) : ℝ))) (hz : (((231269/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((460069/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (4600057/125000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((68977/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((100577/100000 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (520271103/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((68977/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((100577/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (260209193/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((44523/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((44523/100000 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(4642129/500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((44523/100000 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((44523/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(105844091/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((72423/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((158023/100000 : ℚ) : ℝ))) (hy : (((72423/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((158023/100000 : ℚ) : ℝ))) (hz : (((72423/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((158023/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (310999819/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((201931/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((306731/300000 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (977022821/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((201931/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((306731/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1245150007/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((143069/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((143069/300000 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(58272127/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((143069/300000 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((143069/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(60862577/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((203269/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((488069/300000 : ℚ) : ℝ))) (hy : (((203269/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((488069/300000 : ℚ) : ℝ))) (hz : (((203269/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((488069/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (130615057/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((196931/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((311731/300000 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (915908169/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((196931/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((311731/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (149047419/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((152569/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((152569/300000 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(144637001/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((152569/300000 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((152569/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(556990923/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((189269/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((502069/300000 : ℚ) : ℝ))) (hy : (((189269/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((502069/300000 : ℚ) : ℝ))) (hz : (((189269/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((502069/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (52974607/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((63977/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((105577/100000 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (857299863/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((63977/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((105577/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (285630133/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((54023/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((54023/100000 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(88794861/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((54023/100000 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((54023/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(126801587/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((31/10 : ℚ) : ℝ) ≤ p ∧ p ≤ ((388/125 : ℚ) : ℝ)))
    (hx : (((58423/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((172023/100000 : ℚ) : ℝ))) (hy : (((58423/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((172023/100000 : ℚ) : ℝ))) (hz : (((58423/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((172023/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (161533499/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell0Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell0Weight59⟩

#print axioms solution
