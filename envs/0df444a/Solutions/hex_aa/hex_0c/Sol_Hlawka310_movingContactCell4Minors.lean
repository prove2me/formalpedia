-- Prove2me | solution 1 for Hlawka310.movingContactCell4Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:55:42.075358+00:00
-- url     : https://prove2.me/submissions/a7ddc95f-c00d-4cb8-9396-80df9f513785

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

private def minor310Cell4Weight0Corner0 : MinorBoxPowers := ⟨⟨(5370487178319,5374769207305),(5370487178319,5374769207305)⟩,⟨(9539399548080,9539976265634),(9539399548080,9539976265634)⟩,⟨(10474859046376,10475482889424),(10474859046376,10475482889424)⟩,⟨(7865573858223,7872321187915),(7865573858223,7872321187915)⟩,⟨(47786849976103,47805169406797),(47804180969422,47822511293268)⟩⟩
private theorem minor310Cell4Weight0Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1597981147/10000000000 : ℝ)≤minorWeight p (245803/300000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (245803/300000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1597981147/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight0Corner0.range
    (RatInterval.point (245803/300000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight0Corner1 : MinorBoxPowers := ⟨⟨(5370487178319,5374769207305),(5370487178319,5374769207305)⟩,⟨(10474859046376,10475482889424),(10474859046376,10475482889424)⟩,⟨(10474859046376,10475482889424),(10474859046376,10475482889424)⟩,⟨(8134367748416,8140368681587),(8134367748416,8140368681587)⟩,⟨(50780563944950,50800787426653),(50798478757460,50818713766156)⟩⟩
private theorem minor310Cell4Weight0Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1597981147/10000000000 : ℝ)≤minorWeight p (245803/300000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (245803/300000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1597981147/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight0Corner1.range
    (RatInterval.point (245803/300000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight0Corner2 : MinorBoxPowers := ⟨⟨(6445215565769,6448846128528),(6445215565769,6448846128528)⟩,⟨(9539399548080,9539976265634),(9539399548080,9539976265634)⟩,⟨(10474859046376,10475482889424),(10474859046376,10475482889424)⟩,⟨(8397880937965,8403119420354),(8397880937965,8403119420354)⟩,⟨(51232536185356,51253050953381),(51248243790756,51268768699622)⟩⟩
private theorem minor310Cell4Weight0Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1597981147/10000000000 : ℝ)≤minorWeight p (260603/300000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (260603/300000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1597981147/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight0Corner2.range
    (RatInterval.point (260603/300000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight0Corner3 : MinorBoxPowers := ⟨⟨(6445215565769,6448846128528),(6445215565769,6448846128528)⟩,⟨(10474859046376,10475482889424),(10474859046376,10475482889424)⟩,⟨(10474859046376,10475482889424),(10474859046376,10475482889424)⟩,⟨(8684865603977,8689240253827),(8684865603977,8689240253827)⟩,⟨(54310212642477,54332736470947),(54326452108493,54348986653454)⟩⟩
private theorem minor310Cell4Weight0Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1597981147/10000000000 : ℝ)≤minorWeight p (260603/300000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (260603/300000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1597981147/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight0Corner3.range
    (RatInterval.point (260603/300000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight0 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(245803/300000:ℚ), (260603/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1597981147/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight0Corner0Sound p hp) (minor310Cell4Weight0Corner1Sound p hp) (minor310Cell4Weight0Corner2Sound p hp) (minor310Cell4Weight0Corner3Sound p hp)


private def minor310Cell4Weight1Corner0 : MinorBoxPowers := ⟨⟨(9539399548080,9539976265634),(9539399548080,9539976265634)⟩,⟨(9539399548080,9539976265634),(9539399548080,9539976265634)⟩,⟨(6445215565769,6448846128528),(6445215565769,6448846128528)⟩,⟨(9667121039495,9668289953091),(9667121039495,9668289953091)⟩,⟨(48227879605464,48246476716999),(48243058427999,48261665114071)⟩⟩
private theorem minor310Cell4Weight1Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1902132453/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (260603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (260603/300000:ℚ))
  have h0 : (((1902132453/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (260603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight1Corner1 : MinorBoxPowers := ⟨⟨(9539399548080,9539976265634),(9539399548080,9539976265634)⟩,⟨(10474859046376,10475482889424),(10474859046376,10475482889424)⟩,⟨(6445215565769,6448846128528),(6445215565769,6448846128528)⟩,⟨(9997480034021,9997489032772),(9997480034021,9997489032772)⟩,⟨(51232536185356,51253050953381),(51248243790756,51268768699622)⟩⟩
private theorem minor310Cell4Weight1Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1902132453/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (260603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (260603/300000:ℚ))
  have h0 : (((1902132453/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (260603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight1Corner2 : MinorBoxPowers := ⟨⟨(10474859046376,10475482889424),(10474859046376,10475482889424)⟩,⟨(9539399548080,9539976265634),(9539399548080,9539976265634)⟩,⟨(6445215565769,6448846128528),(6445215565769,6448846128528)⟩,⟨(9997480034021,9997489032772),(9997480034021,9997489032772)⟩,⟨(51232536185356,51253050953381),(51248243790756,51268768699622)⟩⟩
private theorem minor310Cell4Weight1Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1902132453/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (260603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (260603/300000:ℚ))
  have h0 : (((1902132453/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (260603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight1Corner3 : MinorBoxPowers := ⟨⟨(10474859046376,10475482889424),(10474859046376,10475482889424)⟩,⟨(10474859046376,10475482889424),(10474859046376,10475482889424)⟩,⟨(6445215565769,6448846128528),(6445215565769,6448846128528)⟩,⟨(10337897130238,10339128539131),(10337897130238,10339128539131)⟩,⟨(54310212642477,54332736470947),(54326452108493,54348986653454)⟩⟩
private theorem minor310Cell4Weight1Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1902132453/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (260603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (260603/300000:ℚ))
  have h0 : (((1902132453/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (260603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight1 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(245803/300000:ℚ), (260603/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1902132453/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(245803/300000:ℚ), (260603/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight1Corner0Sound p hp) (minor310Cell4Weight1Corner1Sound p hp) (minor310Cell4Weight1Corner2Sound p hp) (minor310Cell4Weight1Corner3Sound p hp)


private theorem minor310Cell4Weight2First (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(34897/300000:ℚ), (58697/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (58697/300000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (58697/300000 : ℝ)
  have h2 : (⟨(58697/300000:ℚ), (58697/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (58697/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(3039628763/2500000000000:ℚ), (61986530739/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (34897/300000:ℚ) (12158515052,12263596972)) (right:=powerIntervalFromScaled (58697/300000:ℚ) (61583349878,61986530739)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(10338720002149/1250000000000:ℚ), (41467192225863/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (82709760017192,82934384451726)) (right:=powerIntervalFromScaled (197/100:ℚ) (82709760017192,82934384451726)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(20680479633061/2500000000000:ℚ), (16599274196493/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(721231727203/78125000000:ℚ), (92955935500361/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(30791674939/5000000000000:ℚ), (61986530739/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (58697/300000:ℚ) (61583349878,61986530739)) (right:=powerIntervalFromScaled (58697/300000:ℚ) (61583349878,61986530739)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(253477068097/10000000000000:ℚ), (51076901329/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(92062276575339/10000000000000:ℚ), (11587807304033/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (92062276575339/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell4Weight2Second (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((58697/300000 : ℝ)^p+(197/100 : ℝ)^p) (58697/300000 : ℝ) := by
  let v0 : ℝ := (58697/300000 : ℝ)
  have h0 : (⟨(58697/300000:ℚ), (58697/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (58697/300000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(30791674939/5000000000000:ℚ), (61986530739/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (58697/300000:ℚ) (61583349878,61986530739)) (right:=powerIntervalFromScaled (58697/300000:ℚ) (61583349878,61986530739)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(10338720002149/1250000000000:ℚ), (41467192225863/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (82709760017192,82934384451726)) (right:=powerIntervalFromScaled (197/100:ℚ) (82709760017192,82934384451726)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(8277134336707/1000000000000:ℚ), (16599274196493/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(1847456383953/200000000000:ℚ), (92955935500361/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(253477068097/10000000000000:ℚ), (51076901329/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(18423486938201/2000000000000:ℚ), (11587807304033/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (18423486938201/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell4Weight2Data : MinorBoxPowers := ⟨⟨(61583349878,61986530739),(61583349878,61986530739)⟩,⟨(61583349878,61986530739),(61583349878,61986530739)⟩,⟨(82709760017192,82934384451726),(82709760017192,82934384451726)⟩,⟨(258790313527,262189961353),(258790313527,262189961353)⟩,⟨(348122738168221,348425697019426),(349714997952839,350019733890583)⟩⟩

private theorem minor310Cell4Weight2 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(34897/300000:ℚ), (58697/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(34897/300000:ℚ), (58697/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(3765769/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(34897/300000:ℚ), (58697/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(34897/300000:ℚ), (58697/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell4Weight2First p hp y hy)
  have boundY : minorWeight p (58697/300000 : ℝ) y (197/100 : ℝ)≤minorWeight p (58697/300000 : ℝ) (58697/300000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (58697/300000 : ℝ) y,minorWeight_swap p (58697/300000 : ℝ) (58697/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(58697/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell4Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell4Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (58697/300000:ℚ)) (RatInterval.point_contains (58697/300000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell4Weight2Data.range (RatInterval.point (58697/300000:ℚ)) (RatInterval.point (58697/300000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((3765769/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell4Weight3First (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(34897/300000 : ℝ)^p) (58697/300000 : ℝ) := by
  let v0 : ℝ := (34897/300000 : ℝ)
  have h0 : (⟨(34897/300000:ℚ), (34897/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (34897/300000:ℚ)
  let v2 : ℝ := (58697/300000 : ℝ)
  have h2 : (⟨(58697/300000:ℚ), (58697/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (58697/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(10338720002149/1250000000000:ℚ), (91072579661847/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (82709760017192,82934384451726)) (right:=powerIntervalFromScaled (203/100:ℚ) (90815013980783,91072579661847)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(3039628763/2500000000000:ℚ), (3065899243/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (34897/300000:ℚ) (12158515052,12263596972)) (right:=powerIntervalFromScaled (34897/300000:ℚ) (12158515052,12263596972)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(20680479633061/2500000000000:ℚ), (91084843258819/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(721231727203/78125000000:ℚ), (51007512224939/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(30791674939/5000000000000:ℚ), (61986530739/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (58697/300000:ℚ) (61583349878,61986530739)) (right:=powerIntervalFromScaled (58697/300000:ℚ) (61583349878,61986530739)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(253477068097/10000000000000:ℚ), (51076901329/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(92062276575339/10000000000000:ℚ), (101761547381781/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (92062276575339/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell4Weight3Second (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((58697/300000 : ℝ)^p+(34897/300000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (58697/300000 : ℝ)
  have h0 : (⟨(58697/300000:ℚ), (58697/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (58697/300000:ℚ)
  let v2 : ℝ := (34897/300000 : ℝ)
  have h2 : (⟨(34897/300000:ℚ), (34897/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (34897/300000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(30791674939/5000000000000:ℚ), (61986530739/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (58697/300000:ℚ) (61583349878,61986530739)) (right:=powerIntervalFromScaled (58697/300000:ℚ) (61583349878,61986530739)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(3039628763/2500000000000:ℚ), (3065899243/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (34897/300000:ℚ) (12158515052,12263596972)) (right:=powerIntervalFromScaled (34897/300000:ℚ) (12158515052,12263596972)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(7374186493/1000000000000:ℚ), (74250127711/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(82295921261/10000000000000:ℚ), (83160143037/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(10338720002149/1250000000000:ℚ), (41467192225863/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (82709760017192,82934384451726)) (right:=powerIntervalFromScaled (197/100:ℚ) (82709760017192,82934384451726)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(170216686115381/5000000000000:ℚ), (42711207992639/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-341607368019851/10000000000000:ℚ), (-13614008483509/400000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-13614008483509/400000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell4Weight3Data : MinorBoxPowers := ⟨⟨(61583349878,61986530739),(61583349878,61986530739)⟩,⟨(82709760017192,82934384451726),(82709760017192,82934384451726)⟩,⟨(12158515052,12263596972),(12158515052,12263596972)⟩,⟨(3437764968081,3450899711205),(3437764968081,3450899711205)⟩,⟨(347774034194478,348076604102944),(349363543006892,349667886540176)⟩⟩

private theorem minor310Cell4Weight3 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(34897/300000:ℚ), (58697/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(34897/300000:ℚ), (58697/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(34897/300000 : ℝ)^p) : minorWeight p x y z≤(99228217/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(34897/300000:ℚ), (58697/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(34897/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell4Weight3First p hp y hy)
  have boundY : minorWeight p (58697/300000 : ℝ) y (34897/300000 : ℝ)≤minorWeight p (58697/300000 : ℝ) (197/100 : ℝ) (34897/300000 : ℝ) := by
    rw [minorWeight_swap p (58697/300000 : ℝ) y,minorWeight_swap p (58697/300000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(58697/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell4Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell4Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (58697/300000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (34897/300000:ℚ))
  have exactUpper : ((minor310Cell4Weight3Data.range (RatInterval.point (58697/300000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (34897/300000:ℚ))).hi:ℝ)≤
      (((99228217/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell4Weight4Corner0 : MinorBoxPowers := ⟨⟨(13508484947347,13513700904009),(13508484947347,13513700904009)⟩,⟨(13508484947347,13513700904009),(13508484947347,13513700904009)⟩,⟨(18142345335939,18156223215406),(18142345335939,18156223215406)⟩,⟨(12403776269122,12413356921631),(12403776269122,12413356921631)⟩,⟨(125710162125011,125788163538637),(125823808071320,125901907878401)⟩⟩
private theorem minor310Cell4Weight4Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (444553273/5000000000 : ℝ)≤minorWeight p (330397/300000 : ℝ) (330397/300000 : ℝ) (363197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (330397/300000:ℚ))
    (RatInterval.point_contains (330397/300000:ℚ)) (RatInterval.point_contains (363197/300000:ℚ))
  have h0 : (((444553273/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight4Corner0.range
    (RatInterval.point (330397/300000:ℚ)) (RatInterval.point (330397/300000:ℚ))
    (RatInterval.point (363197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight4Corner1 : MinorBoxPowers := ⟨⟨(13508484947347,13513700904009),(13508484947347,13513700904009)⟩,⟨(18142345335939,18156223215406),(18142345335939,18156223215406)⟩,⟨(18142345335939,18156223215406),(18142345335939,18156223215406)⟩,⟨(13785686427286,13801558769086),(13785686427286,13801558769086)⟩,⟨(148115646382555,148213506692490),(148280364196767,148378373747738)⟩⟩
private theorem minor310Cell4Weight4Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (444553273/5000000000 : ℝ)≤minorWeight p (330397/300000 : ℝ) (363197/300000 : ℝ) (363197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (330397/300000:ℚ))
    (RatInterval.point_contains (363197/300000:ℚ)) (RatInterval.point_contains (363197/300000:ℚ))
  have h0 : (((444553273/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight4Corner1.range
    (RatInterval.point (330397/300000:ℚ)) (RatInterval.point (363197/300000:ℚ))
    (RatInterval.point (363197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight4Corner2 : MinorBoxPowers := ⟨⟨(18142345335939,18156223215406),(18142345335939,18156223215406)⟩,⟨(13508484947347,13513700904009),(13508484947347,13513700904009)⟩,⟨(18142345335939,18156223215406),(18142345335939,18156223215406)⟩,⟨(13785686427286,13801558769086),(13785686427286,13801558769086)⟩,⟨(148115646382555,148213506692490),(148280364196767,148378373747738)⟩⟩
private theorem minor310Cell4Weight4Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (444553273/5000000000 : ℝ)≤minorWeight p (363197/300000 : ℝ) (330397/300000 : ℝ) (363197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (363197/300000:ℚ))
    (RatInterval.point_contains (330397/300000:ℚ)) (RatInterval.point_contains (363197/300000:ℚ))
  have h0 : (((444553273/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight4Corner2.range
    (RatInterval.point (363197/300000:ℚ)) (RatInterval.point (330397/300000:ℚ))
    (RatInterval.point (363197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight4Corner3 : MinorBoxPowers := ⟨⟨(18142345335939,18156223215406),(18142345335939,18156223215406)⟩,⟨(18142345335939,18156223215406),(18142345335939,18156223215406)⟩,⟨(18142345335939,18156223215406),(18142345335939,18156223215406)⟩,⟨(15321555802693,15345005034424),(15321555802693,15345005034424)⟩,⟨(171984213176071,172104144341084),(172205166900414,172325306360042)⟩⟩
private theorem minor310Cell4Weight4Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (444553273/5000000000 : ℝ)≤minorWeight p (363197/300000 : ℝ) (363197/300000 : ℝ) (363197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (363197/300000:ℚ))
    (RatInterval.point_contains (363197/300000:ℚ)) (RatInterval.point_contains (363197/300000:ℚ))
  have h0 : (((444553273/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight4Corner3.range
    (RatInterval.point (363197/300000:ℚ)) (RatInterval.point (363197/300000:ℚ))
    (RatInterval.point (363197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight4 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(330397/300000:ℚ), (363197/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(330397/300000:ℚ), (363197/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(330397/300000:ℚ), (363197/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (444553273/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(330397/300000:ℚ), (363197/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight4Corner0Sound p hp) (minor310Cell4Weight4Corner1Sound p hp) (minor310Cell4Weight4Corner2Sound p hp) (minor310Cell4Weight4Corner3Sound p hp)


private def minor310Cell4Weight5Corner0 : MinorBoxPowers := ⟨⟨(5036940167892,5041370659623),(5036940167892,5041370659623)⟩,⟨(9093431735867,9094539718261),(9093431735867,9094539718261)⟩,⟨(10964801961922,10966098464221),(10964801961922,10966098464221)⟩,⟨(7555615649695,7563182986065),(7555615649695,7563182986065)⟩,⟨(46875101918769,46892850469936),(46896540669888,46914302595066)⟩⟩
private theorem minor310Cell4Weight5Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (305307659/2000000000 : ℝ)≤minorWeight p (240803/300000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (240803/300000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((305307659/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight5Corner0.range
    (RatInterval.point (240803/300000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight5Corner1 : MinorBoxPowers := ⟨⟨(5036940167892,5041370659623),(5036940167892,5041370659623)⟩,⟨(10964801961922,10966098464221),(10964801961922,10966098464221)⟩,⟨(10964801961922,10966098464221),(10964801961922,10966098464221)⟩,⟨(8080964646401,8087116423124),(8080964646401,8087116423124)⟩,⟨(52891793850166,52913386291992),(52914926482387,52936534039817)⟩⟩
private theorem minor310Cell4Weight5Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (305307659/2000000000 : ℝ)≤minorWeight p (240803/300000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (240803/300000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((305307659/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight5Corner1.range
    (RatInterval.point (240803/300000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight5Corner2 : MinorBoxPowers := ⟨⟨(6838936490841,6842268678595),(6838936490841,6842268678595)⟩,⟨(9093431735867,9094539718261),(9093431735867,9094539718261)⟩,⟨(10964801961922,10966098464221),(10964801961922,10966098464221)⟩,⟨(8432366424253,8437502927146),(8432366424253,8437502927146)⟩,⟨(52663523346934,52684966762689),(52682384364019,52703840083982)⟩⟩
private theorem minor310Cell4Weight5Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (305307659/2000000000 : ℝ)≤minorWeight p (265603/300000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (265603/300000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((305307659/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight5Corner2.range
    (RatInterval.point (265603/300000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight5Corner3 : MinorBoxPowers := ⟨⟨(6838936490841,6842268678595),(6838936490841,6842268678595)⟩,⟨(10964801961922,10966098464221),(10964801961922,10966098464221)⟩,⟨(10964801961922,10966098464221),(10964801961922,10966098464221)⟩,⟨(9018676719301,9022004177078),(9018676719301,9022004177078)⟩,⟨(58960042963853,58985682535805),(58980434177364,59006087616419)⟩⟩
private theorem minor310Cell4Weight5Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (305307659/2000000000 : ℝ)≤minorWeight p (265603/300000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (265603/300000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((305307659/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight5Corner3.range
    (RatInterval.point (265603/300000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight5 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(240803/300000:ℚ), (265603/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (305307659/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight5Corner0Sound p hp) (minor310Cell4Weight5Corner1Sound p hp) (minor310Cell4Weight5Corner2Sound p hp) (minor310Cell4Weight5Corner3Sound p hp)


private def minor310Cell4Weight6Corner0 : MinorBoxPowers := ⟨⟨(9093431735867,9094539718261),(9093431735867,9094539718261)⟩,⟨(9093431735867,9094539718261),(9093431735867,9094539718261)⟩,⟨(6838936490841,6842268678595),(6838936490841,6842268678595)⟩,⟨(9340469029098,9342745332701),(9340469029098,9342745332701)⟩,⟨(46657726476790,46675339559865),(46675095963024,46692719861627)⟩⟩
private theorem minor310Cell4Weight6Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (226290269/1250000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (265603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (265603/300000:ℚ))
  have h0 : (((226290269/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (265603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight6Corner1 : MinorBoxPowers := ⟨⟨(9093431735867,9094539718261),(9093431735867,9094539718261)⟩,⟨(10964801961922,10966098464221),(10964801961922,10966098464221)⟩,⟨(6838936490841,6842268678595),(6838936490841,6842268678595)⟩,⟨(9989920544462,9989956524437),(9989920544462,9989956524437)⟩,⟨(52663523346934,52684966762689),(52682384364019,52703840083982)⟩⟩
private theorem minor310Cell4Weight6Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (226290269/1250000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (265603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (265603/300000:ℚ))
  have h0 : (((226290269/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (265603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight6Corner2 : MinorBoxPowers := ⟨⟨(10964801961922,10966098464221),(10964801961922,10966098464221)⟩,⟨(9093431735867,9094539718261),(9093431735867,9094539718261)⟩,⟨(6838936490841,6842268678595),(6838936490841,6842268678595)⟩,⟨(9989920544462,9989956524437),(9989920544462,9989956524437)⟩,⟨(52663523346934,52684966762689),(52682384364019,52703840083982)⟩⟩
private theorem minor310Cell4Weight6Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (226290269/1250000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (265603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (265603/300000:ℚ))
  have h0 : (((226290269/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (265603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight6Corner3 : MinorBoxPowers := ⟨⟨(10964801961922,10966098464221),(10964801961922,10966098464221)⟩,⟨(10964801961922,10966098464221),(10964801961922,10966098464221)⟩,⟨(6838936490841,6842268678595),(6838936490841,6842268678595)⟩,⟨(10682002752532,10684529028874),(10682002752532,10684529028874)⟩,⟨(58960042963853,58985682535805),(58980434177364,59006087616419)⟩⟩
private theorem minor310Cell4Weight6Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (226290269/1250000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (265603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (265603/300000:ℚ))
  have h0 : (((226290269/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (265603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight6 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(240803/300000:ℚ), (265603/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (226290269/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(240803/300000:ℚ), (265603/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight6Corner0Sound p hp) (minor310Cell4Weight6Corner1Sound p hp) (minor310Cell4Weight6Corner2Sound p hp) (minor310Cell4Weight6Corner3Sound p hp)


private theorem minor310Cell4Weight7First (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(25397/300000:ℚ), (68197/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (68197/300000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (68197/300000 : ℝ)
  have h2 : (⟨(68197/300000:ℚ), (68197/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (68197/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(2255655837/5000000000000:ℚ), (24731061729/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25397/300000:ℚ) (4511311674,4556088883)) (right:=powerIntervalFromScaled (68197/300000:ℚ) (98339801841,98924246916)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(78847910793431/10000000000000:ℚ), (39528597149477/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (78847910793431,79057194298954)) (right:=powerIntervalFromScaled (97/50:ℚ) (78847910793431,79057194298954)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(15770484421021/2000000000000:ℚ), (7915611854587/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(87999303069297/10000000000000:ℚ), (709238822171/80000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(98339801841/10000000000000:ℚ), (24731061729/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (68197/300000:ℚ) (98339801841,98924246916)) (right:=powerIntervalFromScaled (68197/300000:ℚ) (98339801841,98924246916)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(404766624377/10000000000000:ℚ), (203783948647/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(87591735172003/10000000000000:ℚ), (44125043073499/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (87591735172003/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell4Weight7Second (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((68197/300000 : ℝ)^p+(97/50 : ℝ)^p) (68197/300000 : ℝ) := by
  let v0 : ℝ := (68197/300000 : ℝ)
  have h0 : (⟨(68197/300000:ℚ), (68197/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (68197/300000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(98339801841/10000000000000:ℚ), (24731061729/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (68197/300000:ℚ) (98339801841,98924246916)) (right:=powerIntervalFromScaled (68197/300000:ℚ) (98339801841,98924246916)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(78847910793431/10000000000000:ℚ), (39528597149477/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (78847910793431,79057194298954)) (right:=powerIntervalFromScaled (97/50:ℚ) (78847910793431,79057194298954)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(9868281324409/1250000000000:ℚ), (7915611854587/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(88104015664323/10000000000000:ℚ), (709238822171/80000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(404766624377/10000000000000:ℚ), (203783948647/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(87696447767029/10000000000000:ℚ), (44125043073499/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (87696447767029/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell4Weight7Data : MinorBoxPowers := ⟨⟨(98339801841,98924246916),(98339801841,98924246916)⟩,⟨(98339801841,98924246916),(98339801841,98924246916)⟩,⟨(78847910793431,79057194298954),(78847910793431,79057194298954)⟩,⟨(362145084742,366462418080),(362145084742,366462418080)⟩,⟨(321806897642551,322080751089742),(323246821972992,323522254705844)⟩⟩

private theorem minor310Cell4Weight7 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(25397/300000:ℚ), (68197/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(25397/300000:ℚ), (68197/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(227753/200000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(25397/300000:ℚ), (68197/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(25397/300000:ℚ), (68197/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell4Weight7First p hp y hy)
  have boundY : minorWeight p (68197/300000 : ℝ) y (97/50 : ℝ)≤minorWeight p (68197/300000 : ℝ) (68197/300000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (68197/300000 : ℝ) y,minorWeight_swap p (68197/300000 : ℝ) (68197/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(68197/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell4Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell4Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (68197/300000:ℚ)) (RatInterval.point_contains (68197/300000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell4Weight7Data.range (RatInterval.point (68197/300000:ℚ)) (RatInterval.point (68197/300000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((227753/200000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell4Weight8First (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(25397/300000 : ℝ)^p) (68197/300000 : ℝ) := by
  let v0 : ℝ := (25397/300000 : ℝ)
  have h0 : (⟨(25397/300000:ℚ), (25397/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25397/300000:ℚ)
  let v2 : ℝ := (68197/300000 : ℝ)
  have h2 : (⟨(68197/300000:ℚ), (68197/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (68197/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(78847910793431/10000000000000:ℚ), (9533793205569/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (78847910793431,79057194298954)) (right:=powerIntervalFromScaled (103/50:ℚ) (95062724859579,95337932055690)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(2255655837/5000000000000:ℚ), (4556088883/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25397/300000:ℚ) (4511311674,4556088883)) (right:=powerIntervalFromScaled (25397/300000:ℚ) (4511311674,4556088883)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(15770484421021/2000000000000:ℚ), (95342488144573/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(87999303069297/10000000000000:ℚ), (53391793360961/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(98339801841/10000000000000:ℚ), (24731061729/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (68197/300000:ℚ) (98339801841,98924246916)) (right:=powerIntervalFromScaled (68197/300000:ℚ) (98339801841,98924246916)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(404766624377/10000000000000:ℚ), (203783948647/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(87591735172003/10000000000000:ℚ), (21275764019509/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (87591735172003/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell4Weight8Second (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((68197/300000 : ℝ)^p+(25397/300000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (68197/300000 : ℝ)
  have h0 : (⟨(68197/300000:ℚ), (68197/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (68197/300000:ℚ)
  let v2 : ℝ := (25397/300000 : ℝ)
  have h2 : (⟨(25397/300000:ℚ), (25397/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25397/300000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(98339801841/10000000000000:ℚ), (24731061729/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (68197/300000:ℚ) (98339801841,98924246916)) (right:=powerIntervalFromScaled (68197/300000:ℚ) (98339801841,98924246916)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(2255655837/5000000000000:ℚ), (4556088883/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25397/300000:ℚ) (4511311674,4556088883)) (right:=powerIntervalFromScaled (25397/300000:ℚ) (4511311674,4556088883)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(20570222703/2000000000000:ℚ), (103480335799/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(57390921341/5000000000000:ℚ), (23179595219/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(78847910793431/10000000000000:ℚ), (39528597149477/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (78847910793431,79057194298954)) (right:=powerIntervalFromScaled (97/50:ℚ) (78847910793431,79057194298954)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(324538000825761/10000000000000:ℚ), (325715640511691/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-325600858669009/10000000000000:ℚ), (-162211051424833/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-162211051424833/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell4Weight8Data : MinorBoxPowers := ⟨⟨(98339801841,98924246916),(98339801841,98924246916)⟩,⟨(78847910793431,79057194298954),(78847910793431,79057194298954)⟩,⟨(4511311674,4556088883),(4511311674,4556088883)⟩,⟨(3997414974809,4010527070117),(3997414974809,4010527070117)⟩,⟨(321165757288199,321438908051166),(322600829456167,322875553479872)⟩⟩

private theorem minor310Cell4Weight8 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(25397/300000:ℚ), (68197/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(25397/300000:ℚ), (68197/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(25397/300000 : ℝ)^p) : minorWeight p x y z≤(15609257/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(25397/300000:ℚ), (68197/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(25397/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell4Weight8First p hp y hy)
  have boundY : minorWeight p (68197/300000 : ℝ) y (25397/300000 : ℝ)≤minorWeight p (68197/300000 : ℝ) (97/50 : ℝ) (25397/300000 : ℝ) := by
    rw [minorWeight_swap p (68197/300000 : ℝ) y,minorWeight_swap p (68197/300000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(68197/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell4Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell4Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (68197/300000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (25397/300000:ℚ))
  have exactUpper : ((minor310Cell4Weight8Data.range (RatInterval.point (68197/300000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (25397/300000:ℚ))).hi:ℝ)≤
      (((15609257/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell4Weight9Corner0 : MinorBoxPowers := ⟨⟨(11803592142356,11806104935609),(11803592142356,11806104935609)⟩,⟨(11803592142356,11806104935609),(11803592142356,11806104935609)⟩,⟨(20411587114777,20430291478637),(20411587114777,20430291478637)⟩,⟨(11261182071298,11265977227544),(11261182071298,11265977227544)⟩,⟨(120425043080069,120498496916629),(120534067928417,120607615009095)⟩⟩
private theorem minor310Cell4Weight9Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (793495499/10000000000 : ℝ)≤minorWeight p (316397/300000 : ℝ) (316397/300000 : ℝ) (377197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (316397/300000:ℚ))
    (RatInterval.point_contains (316397/300000:ℚ)) (RatInterval.point_contains (377197/300000:ℚ))
  have h0 : (((793495499/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight9Corner0.range
    (RatInterval.point (316397/300000:ℚ)) (RatInterval.point (316397/300000:ℚ))
    (RatInterval.point (377197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight9Corner1 : MinorBoxPowers := ⟨⟨(11803592142356,11806104935609),(11803592142356,11806104935609)⟩,⟨(20411587114777,20430291478637),(20411587114777,20430291478637)⟩,⟨(20411587114777,20430291478637),(20411587114777,20430291478637)⟩,⟨(13701711361222,13717186607654),(13701711361222,13717186607654)⟩,⟨(162540147046203,162651241506897),(162747229433984,162858516243856)⟩⟩
private theorem minor310Cell4Weight9Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (793495499/10000000000 : ℝ)≤minorWeight p (316397/300000 : ℝ) (377197/300000 : ℝ) (377197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (316397/300000:ℚ))
    (RatInterval.point_contains (377197/300000:ℚ)) (RatInterval.point_contains (377197/300000:ℚ))
  have h0 : (((793495499/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight9Corner1.range
    (RatInterval.point (316397/300000:ℚ)) (RatInterval.point (377197/300000:ℚ))
    (RatInterval.point (377197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight9Corner2 : MinorBoxPowers := ⟨⟨(20411587114777,20430291478637),(20411587114777,20430291478637)⟩,⟨(11803592142356,11806104935609),(11803592142356,11806104935609)⟩,⟨(20411587114777,20430291478637),(20411587114777,20430291478637)⟩,⟨(13701711361222,13717186607654),(13701711361222,13717186607654)⟩,⟨(162540147046203,162651241506897),(162747229433984,162858516243856)⟩⟩
private theorem minor310Cell4Weight9Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (793495499/10000000000 : ℝ)≤minorWeight p (377197/300000 : ℝ) (316397/300000 : ℝ) (377197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (377197/300000:ℚ))
    (RatInterval.point_contains (316397/300000:ℚ)) (RatInterval.point_contains (377197/300000:ℚ))
  have h0 : (((793495499/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight9Corner2.range
    (RatInterval.point (377197/300000:ℚ)) (RatInterval.point (316397/300000:ℚ))
    (RatInterval.point (377197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight9Corner3 : MinorBoxPowers := ⟨⟨(20411587114777,20430291478637),(20411587114777,20430291478637)⟩,⟨(20411587114777,20430291478637),(20411587114777,20430291478637)⟩,⟨(20411587114777,20430291478637),(20411587114777,20430291478637)⟩,⟨(16671153439987,16701720998438),(16671153439987,16701720998438)⟩,⟨(209618349645252,209774696263244),(209940976744105,210097643174285)⟩⟩
private theorem minor310Cell4Weight9Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (793495499/10000000000 : ℝ)≤minorWeight p (377197/300000 : ℝ) (377197/300000 : ℝ) (377197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (377197/300000:ℚ))
    (RatInterval.point_contains (377197/300000:ℚ)) (RatInterval.point_contains (377197/300000:ℚ))
  have h0 : (((793495499/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight9Corner3.range
    (RatInterval.point (377197/300000:ℚ)) (RatInterval.point (377197/300000:ℚ))
    (RatInterval.point (377197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight9 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(316397/300000:ℚ), (377197/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(316397/300000:ℚ), (377197/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(316397/300000:ℚ), (377197/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (793495499/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(316397/300000:ℚ), (377197/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight9Corner0Sound p hp) (minor310Cell4Weight9Corner1Sound p hp) (minor310Cell4Weight9Corner2Sound p hp) (minor310Cell4Weight9Corner3Sound p hp)


private def minor310Cell4Weight10Corner0 : MinorBoxPowers := ⟨⟨(4717757163086,4722303227043),(4717757163086,4722303227043)⟩,⟨(8661847221659,8663442670822),(8661847221659,8663442670822)⟩,⟨(11470077730289,11472097416476),(11470077730289,11472097416476)⟩,⟨(7252424496014,7260750114215),(7252424496014,7260750114215)⟩,⟨(46107717859273,46124989289361),(46133146636929,46150433827481)⟩⟩
private theorem minor310Cell4Weight10Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (726111461/5000000000 : ℝ)≤minorWeight p (78601/100000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (78601/100000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((726111461/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight10Corner0.range
    (RatInterval.point (78601/100000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight10Corner1 : MinorBoxPowers := ⟨⟨(4717757163086,4722303227043),(4717757163086,4722303227043)⟩,⟨(11470077730289,11472097416476),(11470077730289,11472097416476)⟩,⟨(11470077730289,11472097416476),(11470077730289,11472097416476)⟩,⟨(8022129810220,8028446317627),(8022129810220,8028446317627)⟩,⟨(55188454932701,55211560016558),(55217222773273,55240346955087)⟩⟩
private theorem minor310Cell4Weight10Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (726111461/5000000000 : ℝ)≤minorWeight p (78601/100000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (78601/100000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((726111461/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight10Corner1.range
    (RatInterval.point (78601/100000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight10Corner2 : MinorBoxPowers := ⟨⟨(7248688201518,7251679037727),(7248688201518,7251679037727)⟩,⟨(8661847221659,8663442670822),(8661847221659,8663442670822)⟩,⟨(11470077730289,11472097416476),(11470077730289,11472097416476)⟩,⟨(8461366189197,8466416546004),(8461366189197,8466416546004)⟩,⟨(54262551683454,54285044067136),(54284535323446,54307042209777)⟩⟩
private theorem minor310Cell4Weight10Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (726111461/5000000000 : ℝ)≤minorWeight p (90201/100000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (90201/100000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((726111461/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight10Corner2.range
    (RatInterval.point (90201/100000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight10Corner3 : MinorBoxPowers := ⟨⟨(7248688201518,7251679037727),(7248688201518,7251679037727)⟩,⟨(11470077730289,11472097416476),(11470077730289,11472097416476)⟩,⟨(11470077730289,11472097416476),(11470077730289,11472097416476)⟩,⟨(9359377402530,9361590699726),(9359377402530,9361590699726)⟩,⟨(63929098437391,63958166979224),(63954097569732,63983183608443)⟩⟩
private theorem minor310Cell4Weight10Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (726111461/5000000000 : ℝ)≤minorWeight p (90201/100000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (90201/100000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((726111461/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight10Corner3.range
    (RatInterval.point (90201/100000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight10 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(78601/100000:ℚ), (90201/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (726111461/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight10Corner0Sound p hp) (minor310Cell4Weight10Corner1Sound p hp) (minor310Cell4Weight10Corner2Sound p hp) (minor310Cell4Weight10Corner3Sound p hp)


private def minor310Cell4Weight11Corner0 : MinorBoxPowers := ⟨⟨(8661847221659,8663442670822),(8661847221659,8663442670822)⟩,⟨(8661847221659,8663442670822),(8661847221659,8663442670822)⟩,⟨(7248688201518,7251679037727),(7248688201518,7251679037727)⟩,⟨(9020021076844,9023344227219),(9020021076844,9023344227219)⟩,⟨(45247077911636,45263817967008),(45266192326125,45282944139781)⟩⟩
private theorem minor310Cell4Weight11Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (431063969/2500000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (90201/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (90201/100000:ℚ))
  have h0 : (((431063969/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (90201/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight11Corner1 : MinorBoxPowers := ⟨⟨(8661847221659,8663442670822),(8661847221659,8663442670822)⟩,⟨(11470077730289,11472097416476),(11470077730289,11472097416476)⟩,⟨(7248688201518,7251679037727),(7248688201518,7251679037727)⟩,⟨(9977322757257,9977403655839),(9977322757257,9977403655839)⟩,⟨(54262551683454,54285044067136),(54284535323446,54307042209777)⟩⟩
private theorem minor310Cell4Weight11Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (431063969/2500000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (90201/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (90201/100000:ℚ))
  have h0 : (((431063969/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (90201/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight11Corner2 : MinorBoxPowers := ⟨⟨(11470077730289,11472097416476),(11470077730289,11472097416476)⟩,⟨(8661847221659,8663442670822),(8661847221659,8663442670822)⟩,⟨(7248688201518,7251679037727),(7248688201518,7251679037727)⟩,⟨(9977322757257,9977403655839),(9977322757257,9977403655839)⟩,⟨(54262551683454,54285044067136),(54284535323446,54307042209777)⟩⟩
private theorem minor310Cell4Weight11Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (431063969/2500000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (90201/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (90201/100000:ℚ))
  have h0 : (((431063969/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (90201/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight11Corner3 : MinorBoxPowers := ⟨⟨(11470077730289,11472097416476),(11470077730289,11472097416476)⟩,⟨(11470077730289,11472097416476),(11470077730289,11472097416476)⟩,⟨(7248688201518,7251679037727),(7248688201518,7251679037727)⟩,⟨(11032338033968,11036223591324),(11032338033968,11036223591324)⟩,⟨(63929098437391,63958166979224),(63954097569732,63983183608443)⟩⟩
private theorem minor310Cell4Weight11Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (431063969/2500000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (90201/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (90201/100000:ℚ))
  have h0 : (((431063969/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (90201/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight11 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(78601/100000:ℚ), (90201/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (431063969/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(78601/100000:ℚ), (90201/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight11Corner0Sound p hp) (minor310Cell4Weight11Corner1Sound p hp) (minor310Cell4Weight11Corner2Sound p hp) (minor310Cell4Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell4Weight12First (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(5299/100000:ℚ), (25899/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (25899/100000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (25899/100000 : ℝ)
  have h2 : (⟨(25899/100000:ℚ), (25899/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25899/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(522943817/5000000000000:ℚ), (148521666763/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5299/100000:ℚ) (1045887634,1058249943)) (right:=powerIntervalFromScaled (25899/100000:ℚ) (147721240619,148521666763)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(9388797784639/1250000000000:ℚ), (75305050797223/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (75110382277112,75305050797223)) (right:=powerIntervalFromScaled (191/100:ℚ) (75110382277112,75305050797223)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(37555714082373/5000000000000:ℚ), (37726786231993/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(5239022114491/625000000000:ℚ), (16901600231933/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(147721240619/10000000000000:ℚ), (148521666763/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25899/100000:ℚ) (147721240619,148521666763)) (right:=powerIntervalFromScaled (25899/100000:ℚ) (147721240619,148521666763)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(608020626387/10000000000000:ℚ), (76488658383/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(10401555570599/1250000000000:ℚ), (41949990266639/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (10401555570599/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell4Weight12Second (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((25899/100000 : ℝ)^p+(191/100 : ℝ)^p) (25899/100000 : ℝ) := by
  let v0 : ℝ := (25899/100000 : ℝ)
  have h0 : (⟨(25899/100000:ℚ), (25899/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25899/100000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(147721240619/10000000000000:ℚ), (148521666763/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25899/100000:ℚ) (147721240619,148521666763)) (right:=powerIntervalFromScaled (25899/100000:ℚ) (147721240619,148521666763)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(9388797784639/1250000000000:ℚ), (75305050797223/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (75110382277112,75305050797223)) (right:=powerIntervalFromScaled (191/100:ℚ) (75110382277112,75305050797223)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(75258103517731/10000000000000:ℚ), (37726786231993/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(83988043525787/10000000000000:ℚ), (16901600231933/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(608020626387/10000000000000:ℚ), (76488658383/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(83376134258723/10000000000000:ℚ), (41949990266639/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (83376134258723/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell4Weight12Data : MinorBoxPowers := ⟨⟨(147721240619,148521666763),(147721240619,148521666763)⟩,⟨(147721240619,148521666763),(147721240619,148521666763)⟩,⟨(75110382277112,75305050797223),(75110382277112,75305050797223)⟩,⟨(485013592881,490283916010),(485013592881,490283916010)⟩,⟨(297323523439413,297570771830005),(298624084460364,298872734023640)⟩⟩

private theorem minor310Cell4Weight12 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(5299/100000:ℚ), (25899/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(5299/100000:ℚ), (25899/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(8244957/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(5299/100000:ℚ), (25899/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(5299/100000:ℚ), (25899/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell4Weight12First p hp y hy)
  have boundY : minorWeight p (25899/100000 : ℝ) y (191/100 : ℝ)≤minorWeight p (25899/100000 : ℝ) (25899/100000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (25899/100000 : ℝ) y,minorWeight_swap p (25899/100000 : ℝ) (25899/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(25899/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell4Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell4Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (25899/100000:ℚ)) (RatInterval.point_contains (25899/100000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell4Weight12Data.range (RatInterval.point (25899/100000:ℚ)) (RatInterval.point (25899/100000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((8244957/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell4Weight13First (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(5299/100000 : ℝ)^p) (25899/100000 : ℝ) := by
  let v0 : ℝ := (5299/100000 : ℝ)
  have h0 : (⟨(5299/100000:ℚ), (5299/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5299/100000:ℚ)
  let v2 : ℝ := (25899/100000 : ℝ)
  have h2 : (⟨(25899/100000:ℚ), (25899/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25899/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(9388797784639/1250000000000:ℚ), (49868512835113/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (75110382277112,75305050797223)) (right:=powerIntervalFromScaled (209/100:ℚ) (99443368624350,99737025670226)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(522943817/5000000000000:ℚ), (1058249943/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5299/100000:ℚ) (1045887634,1058249943)) (right:=powerIntervalFromScaled (5299/100000:ℚ) (1045887634,1058249943)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(37555714082373/5000000000000:ℚ), (99738083920169/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(5239022114491/625000000000:ℚ), (11170665399059/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(147721240619/10000000000000:ℚ), (148521666763/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25899/100000:ℚ) (147721240619,148521666763)) (right:=powerIntervalFromScaled (25899/100000:ℚ) (147721240619,148521666763)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(608020626387/10000000000000:ℚ), (76488658383/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(10401555570599/1250000000000:ℚ), (111098633364203/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (10401555570599/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell4Weight13Second (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((25899/100000 : ℝ)^p+(5299/100000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (25899/100000 : ℝ)
  have h0 : (⟨(25899/100000:ℚ), (25899/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25899/100000:ℚ)
  let v2 : ℝ := (5299/100000 : ℝ)
  have h2 : (⟨(5299/100000:ℚ), (5299/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5299/100000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(147721240619/10000000000000:ℚ), (148521666763/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25899/100000:ℚ) (147721240619,148521666763)) (right:=powerIntervalFromScaled (25899/100000:ℚ) (147721240619,148521666763)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(522943817/5000000000000:ℚ), (1058249943/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5299/100000:ℚ) (1045887634,1058249943)) (right:=powerIntervalFromScaled (5299/100000:ℚ) (1045887634,1058249943)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(148767128253/10000000000000:ℚ), (74789958353/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(16602411513/1000000000000:ℚ), (167529506711/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(9388797784639/1250000000000:ℚ), (75305050797223/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (75110382277112,75305050797223)) (right:=powerIntervalFromScaled (191/100:ℚ) (75110382277112,75305050797223)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(19322145840787/625000000000:ℚ), (310256809284559/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-310090785169429/10000000000000:ℚ), (-308986803945881/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-308986803945881/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell4Weight13Data : MinorBoxPowers := ⟨⟨(147721240619,148521666763),(147721240619,148521666763)⟩,⟨(75110382277112,75305050797223),(75110382277112,75305050797223)⟩,⟨(1045887634,1058249943),(1045887634,1058249943)⟩,⟨(4546051239320,4558868455500),(4546051239320,4558868455500)⟩,⟨(296353092084996,296599295880267),(297646717155460,297894313612030)⟩⟩

private theorem minor310Cell4Weight13 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(5299/100000:ℚ), (25899/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(5299/100000:ℚ), (25899/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(5299/100000 : ℝ)^p) : minorWeight p x y z≤(153832323/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(5299/100000:ℚ), (25899/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(5299/100000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell4Weight13First p hp y hy)
  have boundY : minorWeight p (25899/100000 : ℝ) y (5299/100000 : ℝ)≤minorWeight p (25899/100000 : ℝ) (191/100 : ℝ) (5299/100000 : ℝ) := by
    rw [minorWeight_swap p (25899/100000 : ℝ) y,minorWeight_swap p (25899/100000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(25899/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell4Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell4Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (25899/100000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (5299/100000:ℚ))
  have exactUpper : ((minor310Cell4Weight13Data.range (RatInterval.point (25899/100000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (5299/100000:ℚ))).hi:ℝ)≤
      (((153832323/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell4Weight14Corner0 : MinorBoxPowers := ⟨⟨(10251079291461,10251405619222),(10251079291461,10251405619222)⟩,⟨(10251079291461,10251405619222),(10251079291461,10251405619222)⟩,⟨(22866231550451,22890521867996),(22866231550451,22890521867996)⟩,⟨(10179215086717,10179863177174),(10179215086717,10179863177174)⟩,⟨(117452490704598,117523411651246),(117565937499428,117636954777542)⟩⟩
private theorem minor310Cell4Weight14Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (711108701/10000000000 : ℝ)≤minorWeight p (100799/100000 : ℝ) (100799/100000 : ℝ) (130399/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (100799/100000:ℚ))
    (RatInterval.point_contains (100799/100000:ℚ)) (RatInterval.point_contains (130399/100000:ℚ))
  have h0 : (((711108701/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight14Corner0.range
    (RatInterval.point (100799/100000:ℚ)) (RatInterval.point (100799/100000:ℚ))
    (RatInterval.point (130399/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight14Corner1 : MinorBoxPowers := ⟨⟨(10251079291461,10251405619222),(10251079291461,10251405619222)⟩,⟨(22866231550451,22890521867996),(22866231550451,22890521867996)⟩,⟨(22866231550451,22890521867996),(22866231550451,22890521867996)⟩,⟨(13567605919708,13582450865755),(13567605919708,13582450865755)⟩,⟨(180322544386779,180450383637077),(180587125853870,180715217605280)⟩⟩
private theorem minor310Cell4Weight14Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (711108701/10000000000 : ℝ)≤minorWeight p (100799/100000 : ℝ) (130399/100000 : ℝ) (130399/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (100799/100000:ℚ))
    (RatInterval.point_contains (130399/100000:ℚ)) (RatInterval.point_contains (130399/100000:ℚ))
  have h0 : (((711108701/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight14Corner1.range
    (RatInterval.point (100799/100000:ℚ)) (RatInterval.point (130399/100000:ℚ))
    (RatInterval.point (130399/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight14Corner2 : MinorBoxPowers := ⟨⟨(22866231550451,22890521867996),(22866231550451,22890521867996)⟩,⟨(10251079291461,10251405619222),(10251079291461,10251405619222)⟩,⟨(22866231550451,22890521867996),(22866231550451,22890521867996)⟩,⟨(13567605919708,13582450865755),(13567605919708,13582450865755)⟩,⟨(180322544386779,180450383637077),(180587125853870,180715217605280)⟩⟩
private theorem minor310Cell4Weight14Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (711108701/10000000000 : ℝ)≤minorWeight p (130399/100000 : ℝ) (100799/100000 : ℝ) (130399/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (130399/100000:ℚ))
    (RatInterval.point_contains (100799/100000:ℚ)) (RatInterval.point_contains (130399/100000:ℚ))
  have h0 : (((711108701/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight14Corner2.range
    (RatInterval.point (130399/100000:ℚ)) (RatInterval.point (100799/100000:ℚ))
    (RatInterval.point (130399/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight14Corner3 : MinorBoxPowers := ⟨⟨(22866231550451,22890521867996),(22866231550451,22890521867996)⟩,⟨(22866231550451,22890521867996),(22866231550451,22890521867996)⟩,⟨(22866231550451,22890521867996),(22866231550451,22890521867996)⟩,⟨(18083902228639,18122342934264),(18083902228639,18122342934264)⟩,⟨(253651629121275,253852678937472),(254104217225355,254305736862011)⟩⟩
private theorem minor310Cell4Weight14Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (711108701/10000000000 : ℝ)≤minorWeight p (130399/100000 : ℝ) (130399/100000 : ℝ) (130399/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (130399/100000:ℚ))
    (RatInterval.point_contains (130399/100000:ℚ)) (RatInterval.point_contains (130399/100000:ℚ))
  have h0 : (((711108701/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight14Corner3.range
    (RatInterval.point (130399/100000:ℚ)) (RatInterval.point (130399/100000:ℚ))
    (RatInterval.point (130399/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight14 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(100799/100000:ℚ), (130399/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(100799/100000:ℚ), (130399/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(100799/100000:ℚ), (130399/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (711108701/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(100799/100000:ℚ), (130399/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight14Corner0Sound p hp) (minor310Cell4Weight14Corner1Sound p hp) (minor310Cell4Weight14Corner2Sound p hp) (minor310Cell4Weight14Corner3Sound p hp)


private def minor310Cell4Weight15Corner0 : MinorBoxPowers := ⟨⟨(4412604543044,4417235227446),(4412604543044,4417235227446)⟩,⟨(8244397126056,8246437880196),(8244397126056,8246437880196)⟩,⟨(11990935756122,11993730876786),(11990935756122,11993730876786)⟩,⟨(6955971824619,6964995208916),(6955971824619,6964995208916)⟩,⟨(45480923145257,45497807186953),(45510256906920,45527159031234)⟩⟩
private theorem minor310Cell4Weight15Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (172283719/1250000000 : ℝ)≤minorWeight p (230803/300000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (230803/300000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((172283719/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight15Corner0.range
    (RatInterval.point (230803/300000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight15Corner1 : MinorBoxPowers := ⟨⟨(4412604543044,4417235227446),(4412604543044,4417235227446)⟩,⟨(11990935756122,11993730876786),(11990935756122,11993730876786)⟩,⟨(11990935756122,11993730876786),(11990935756122,11993730876786)⟩,⟨(7957876359324,7964371012899),(7957876359324,7964371012899)⟩,⟨(57678502578927,57703274130167),(57713367903365,57738162978101)⟩⟩
private theorem minor310Cell4Weight15Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (172283719/1250000000 : ℝ)≤minorWeight p (230803/300000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (230803/300000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((172283719/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight15Corner1.range
    (RatInterval.point (230803/300000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight15Corner2 : MinorBoxPowers := ⟨⟨(7674809069771,7677413453025),(7674809069771,7677413453025)⟩,⟨(8244397126056,8246437880196),(8244397126056,8246437880196)⟩,⟨(11990935756122,11993730876786),(11990935756122,11993730876786)⟩,⟨(8484874133428,8489854398253),(8484874133428,8489854398253)⟩,⟨(56036143050262,56059812418459),(56061227453979,56084913568359)⟩⟩
private theorem minor310Cell4Weight15Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (172283719/1250000000 : ℝ)≤minorWeight p (275603/300000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (275603/300000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((172283719/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight15Corner2.range
    (RatInterval.point (275603/300000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight15Corner3 : MinorBoxPowers := ⟨⟨(7674809069771,7677413453025),(7674809069771,7677413453025)⟩,⟨(11990935756122,11993730876786),(11990935756122,11993730876786)⟩,⟨(11990935756122,11993730876786),(11990935756122,11993730876786)⟩,⟨(9706994361201,9708025381930),(9706994361201,9708025381930)⟩,⟨(69233975104556,69266808810169),(69264069901012,69296925258403)⟩⟩
private theorem minor310Cell4Weight15Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (172283719/1250000000 : ℝ)≤minorWeight p (275603/300000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (275603/300000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((172283719/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight15Corner3.range
    (RatInterval.point (275603/300000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight15 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(230803/300000:ℚ), (275603/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (172283719/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight15Corner0Sound p hp) (minor310Cell4Weight15Corner1Sound p hp) (minor310Cell4Weight15Corner2Sound p hp) (minor310Cell4Weight15Corner3Sound p hp)


private def minor310Cell4Weight16Corner0 : MinorBoxPowers := ⟨⟨(8244397126056,8246437880196),(8244397126056,8246437880196)⟩,⟨(8244397126056,8246437880196),(8244397126056,8246437880196)⟩,⟨(7674809069771,7677413453025),(7674809069771,7677413453025)⟩,⟨(8705754020105,8710064463219),(8705754020105,8710064463219)⟩,⟨(43990359403220,44006330769242),(44010798712884,44026782511145)⟩⟩
private theorem minor310Cell4Weight16Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (821748141/5000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (275603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (275603/300000:ℚ))
  have h0 : (((821748141/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (275603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight16Corner1 : MinorBoxPowers := ⟨⟨(8244397126056,8246437880196),(8244397126056,8246437880196)⟩,⟨(11990935756122,11993730876786),(11990935756122,11993730876786)⟩,⟨(7674809069771,7677413453025),(7674809069771,7677413453025)⟩,⟨(9959688718331,9959832397664),(9959688718331,9959832397664)⟩,⟨(56036143050262,56059812418459),(56061227453979,56084913568359)⟩⟩
private theorem minor310Cell4Weight16Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (821748141/5000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (275603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (275603/300000:ℚ))
  have h0 : (((821748141/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (275603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight16Corner2 : MinorBoxPowers := ⟨⟨(11990935756122,11993730876786),(11990935756122,11993730876786)⟩,⟨(8244397126056,8246437880196),(8244397126056,8246437880196)⟩,⟨(7674809069771,7677413453025),(7674809069771,7677413453025)⟩,⟨(9959688718331,9959832397664),(9959688718331,9959832397664)⟩,⟨(56036143050262,56059812418459),(56061227453979,56084913568359)⟩⟩
private theorem minor310Cell4Weight16Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (821748141/5000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (275603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (275603/300000:ℚ))
  have h0 : (((821748141/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (275603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight16Corner3 : MinorBoxPowers := ⟨⟨(11990935756122,11993730876786),(11990935756122,11993730876786)⟩,⟨(11990935756122,11993730876786),(11990935756122,11993730876786)⟩,⟨(7674809069771,7677413453025),(7674809069771,7677413453025)⟩,⟨(11388923906182,11394234105052),(11388923906182,11394234105052)⟩,⟨(69233975104556,69266808810169),(69264069901012,69296925258403)⟩⟩
private theorem minor310Cell4Weight16Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (821748141/5000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (275603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (275603/300000:ℚ))
  have h0 : (((821748141/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (275603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight16 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(230803/300000:ℚ), (275603/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (821748141/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(230803/300000:ℚ), (275603/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight16Corner0Sound p hp) (minor310Cell4Weight16Corner1Sound p hp) (minor310Cell4Weight16Corner2Sound p hp) (minor310Cell4Weight16Corner3Sound p hp)


private theorem minor310Cell4Weight17First (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(6397/300000:ℚ), (87197/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (87197/300000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (87197/300000 : ℝ)
  have h2 : (⟨(87197/300000:ℚ), (87197/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (87197/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(30549063/5000000000000:ℚ), (53190367147/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6397/300000:ℚ) (61098126,62045814)) (right:=powerIntervalFromScaled (87197/300000:ℚ) (211712499996,212761468588)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(17873757729477/2500000000000:ℚ), (71675790219169/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (71495030917908,71675790219169)) (right:=powerIntervalFromScaled (47/25:ℚ) (71495030917908,71675790219169)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(35747546008017/5000000000000:ℚ), (71888551687757/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(79788522689893/10000000000000:ℚ), (5032198618143/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(52928124999/2500000000000:ℚ), (53190367147/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (87197/300000:ℚ) (211712499996,212761468588)) (right:=powerIntervalFromScaled (87197/300000:ℚ) (211712499996,212761468588)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(871408649983/10000000000000:ℚ), (876577250583/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(7891194543931/1000000000000:ℚ), (15928753848061/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (7891194543931/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell4Weight17Second (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((87197/300000 : ℝ)^p+(47/25 : ℝ)^p) (87197/300000 : ℝ) := by
  let v0 : ℝ := (87197/300000 : ℝ)
  have h0 : (⟨(87197/300000:ℚ), (87197/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (87197/300000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(52928124999/2500000000000:ℚ), (53190367147/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (87197/300000:ℚ) (211712499996,212761468588)) (right:=powerIntervalFromScaled (87197/300000:ℚ) (211712499996,212761468588)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(17873757729477/2500000000000:ℚ), (71675790219169/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (71495030917908,71675790219169)) (right:=powerIntervalFromScaled (47/25:ℚ) (71495030917908,71675790219169)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(4481671463619/625000000000:ℚ), (71888551687757/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(4001236282719/500000000000:ℚ), (5032198618143/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(871408649983/10000000000000:ℚ), (876577250583/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(79148148403797/10000000000000:ℚ), (15928753848061/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (79148148403797/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell4Weight17Data : MinorBoxPowers := ⟨⟨(211712499996,212761468588),(211712499996,212761468588)⟩,⟨(211712499996,212761468588),(211712499996,212761468588)⟩,⟨(71495030917908,71675790219169),(71495030917908,71675790219169)⟩,⟨(628017645779,634256321193),(628017645779,634256321193)⟩,⟨(274599568714148,274822566053699),(275772889057363,275997127587496)⟩⟩

private theorem minor310Cell4Weight17 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(6397/300000:ℚ), (87197/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(6397/300000:ℚ), (87197/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(23097499/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(6397/300000:ℚ), (87197/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(6397/300000:ℚ), (87197/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell4Weight17First p hp y hy)
  have boundY : minorWeight p (87197/300000 : ℝ) y (47/25 : ℝ)≤minorWeight p (87197/300000 : ℝ) (87197/300000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (87197/300000 : ℝ) y,minorWeight_swap p (87197/300000 : ℝ) (87197/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(87197/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell4Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell4Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (87197/300000:ℚ)) (RatInterval.point_contains (87197/300000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell4Weight17Data.range (RatInterval.point (87197/300000:ℚ)) (RatInterval.point (87197/300000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((23097499/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell4Weight18First (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(6397/300000 : ℝ)^p) (87197/300000 : ℝ) := by
  let v0 : ℝ := (6397/300000 : ℝ)
  have h0 : (⟨(6397/300000:ℚ), (6397/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6397/300000:ℚ)
  let v2 : ℝ := (87197/300000 : ℝ)
  have h2 : (⟨(87197/300000:ℚ), (87197/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (87197/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(17873757729477/2500000000000:ℚ), (52136021902227/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (71495030917908,71675790219169)) (right:=powerIntervalFromScaled (53/25:ℚ) (103959107565431,104272043804454)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(30549063/5000000000000:ℚ), (31022907/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6397/300000:ℚ) (61098126,62045814)) (right:=powerIntervalFromScaled (6397/300000:ℚ) (61098126,62045814)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(35747546008017/5000000000000:ℚ), (26068026462567/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(79788522689893/10000000000000:ℚ), (116784758552301/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(52928124999/2500000000000:ℚ), (53190367147/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (87197/300000:ℚ) (211712499996,212761468588)) (right:=powerIntervalFromScaled (87197/300000:ℚ) (211712499996,212761468588)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(871408649983/10000000000000:ℚ), (876577250583/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(7891194543931/1000000000000:ℚ), (57956674951159/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (7891194543931/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell4Weight18Second (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((87197/300000 : ℝ)^p+(6397/300000 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (87197/300000 : ℝ)
  have h0 : (⟨(87197/300000:ℚ), (87197/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (87197/300000:ℚ)
  let v2 : ℝ := (6397/300000 : ℝ)
  have h2 : (⟨(6397/300000:ℚ), (6397/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6397/300000:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(52928124999/2500000000000:ℚ), (53190367147/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (87197/300000:ℚ) (211712499996,212761468588)) (right:=powerIntervalFromScaled (87197/300000:ℚ) (211712499996,212761468588)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(30549063/5000000000000:ℚ), (31022907/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6397/300000:ℚ) (61098126,62045814)) (right:=powerIntervalFromScaled (6397/300000:ℚ) (61098126,62045814)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(105886799061/5000000000000:ℚ), (106411757201/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(14771208469/625000000000:ℚ), (238362336131/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(17873757729477/2500000000000:ℚ), (71675790219169/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (71495030917908,71675790219169)) (right:=powerIntervalFromScaled (47/25:ℚ) (71495030917908,71675790219169)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(294273547258109/10000000000000:ℚ), (295304255702977/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-295067916367473/10000000000000:ℚ), (-147017592460989/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-147017592460989/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell4Weight18Data : MinorBoxPowers := ⟨⟨(211712499996,212761468588),(211712499996,212761468588)⟩,⟨(71495030917908,71675790219169),(71495030917908,71675790219169)⟩,⟨(61098126,62045814),(61098126,62045814)⟩,⟨(5082094243492,5094394371460),(5082094243492,5094394371460)⟩,⟨(273244015364703,273465580270940),(274408275661973,274631070759657)⟩⟩

private theorem minor310Cell4Weight18 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(6397/300000:ℚ), (87197/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(6397/300000:ℚ), (87197/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(6397/300000 : ℝ)^p) : minorWeight p x y z≤(93220603/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(6397/300000:ℚ), (87197/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(6397/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell4Weight18First p hp y hy)
  have boundY : minorWeight p (87197/300000 : ℝ) y (6397/300000 : ℝ)≤minorWeight p (87197/300000 : ℝ) (47/25 : ℝ) (6397/300000 : ℝ) := by
    rw [minorWeight_swap p (87197/300000 : ℝ) y,minorWeight_swap p (87197/300000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(87197/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell4Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell4Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (87197/300000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (6397/300000:ℚ))
  have exactUpper : ((minor310Cell4Weight18Data.range (RatInterval.point (87197/300000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (6397/300000:ℚ))).hi:ℝ)≤
      (((93220603/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell4Weight19Corner0 : MinorBoxPowers := ⟨⟨(8842046389247,8843441578700),(8842046389247,8843441578700)⟩,⟨(8842046389247,8843441578700),(8842046389247,8843441578700)⟩,⟨(25513974419522,25544669942932),(25513974419522,25544669942932)⟩,⟨(9154352752165,9157241916841),(9154352752165,9157241916841)⟩,⟨(116679004461798,116749269333011),(116830910477655,116901304097444)⟩⟩
private theorem minor310Cell4Weight19Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (319868677/5000000000 : ℝ)≤minorWeight p (288397/300000 : ℝ) (288397/300000 : ℝ) (405197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (288397/300000:ℚ))
    (RatInterval.point_contains (288397/300000:ℚ)) (RatInterval.point_contains (405197/300000:ℚ))
  have h0 : (((319868677/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight19Corner0.range
    (RatInterval.point (288397/300000:ℚ)) (RatInterval.point (288397/300000:ℚ))
    (RatInterval.point (405197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight19Corner1 : MinorBoxPowers := ⟨⟨(8842046389247,8843441578700),(8842046389247,8843441578700)⟩,⟨(25513974419522,25544669942932),(25513974419522,25544669942932)⟩,⟨(25513974419522,25544669942932),(25513974419522,25544669942932)⟩,⟨(13383525368028,13397512911429),(13383525368028,13397512911429)⟩,⟨(201833453198984,201982120217374),(202188980749528,202337996902878)⟩⟩
private theorem minor310Cell4Weight19Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (319868677/5000000000 : ℝ)≤minorWeight p (288397/300000 : ℝ) (405197/300000 : ℝ) (405197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (288397/300000:ℚ))
    (RatInterval.point_contains (405197/300000:ℚ)) (RatInterval.point_contains (405197/300000:ℚ))
  have h0 : (((319868677/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight19Corner1.range
    (RatInterval.point (288397/300000:ℚ)) (RatInterval.point (405197/300000:ℚ))
    (RatInterval.point (405197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight19Corner2 : MinorBoxPowers := ⟨⟨(25513974419522,25544669942932),(25513974419522,25544669942932)⟩,⟨(8842046389247,8843441578700),(8842046389247,8843441578700)⟩,⟨(25513974419522,25544669942932),(25513974419522,25544669942932)⟩,⟨(13383525368028,13397512911429),(13383525368028,13397512911429)⟩,⟨(201833453198984,201982120217374),(202188980749528,202337996902878)⟩⟩
private theorem minor310Cell4Weight19Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (319868677/5000000000 : ℝ)≤minorWeight p (405197/300000 : ℝ) (288397/300000 : ℝ) (405197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (405197/300000:ℚ))
    (RatInterval.point_contains (288397/300000:ℚ)) (RatInterval.point_contains (405197/300000:ℚ))
  have h0 : (((319868677/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight19Corner2.range
    (RatInterval.point (405197/300000:ℚ)) (RatInterval.point (288397/300000:ℚ))
    (RatInterval.point (405197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight19Corner3 : MinorBoxPowers := ⟨⟨(25513974419522,25544669942932),(25513974419522,25544669942932)⟩,⟨(25513974419522,25544669942932),(25513974419522,25544669942932)⟩,⟨(25513974419522,25544669942932),(25513974419522,25544669942932)⟩,⟨(19560338462531,19607432340798),(19560338462531,19607432340798)⟩,⟨(304883546698893,305138959287457),(305499685485743,305755765495278)⟩⟩
private theorem minor310Cell4Weight19Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (319868677/5000000000 : ℝ)≤minorWeight p (405197/300000 : ℝ) (405197/300000 : ℝ) (405197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (405197/300000:ℚ))
    (RatInterval.point_contains (405197/300000:ℚ)) (RatInterval.point_contains (405197/300000:ℚ))
  have h0 : (((319868677/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight19Corner3.range
    (RatInterval.point (405197/300000:ℚ)) (RatInterval.point (405197/300000:ℚ))
    (RatInterval.point (405197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight19 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(288397/300000:ℚ), (405197/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(288397/300000:ℚ), (405197/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(288397/300000:ℚ), (405197/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (319868677/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(288397/300000:ℚ), (405197/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight19Corner0Sound p hp) (minor310Cell4Weight19Corner1Sound p hp) (minor310Cell4Weight19Corner2Sound p hp) (minor310Cell4Weight19Corner3Sound p hp)


private def minor310Cell4Weight20Corner0 : MinorBoxPowers := ⟨⟨(4121149534845,4125835793649),(4121149534845,4125835793649)⟩,⟨(7840833038343,7843278553359),(7840833038343,7843278553359)⟩,⟨(12527625859718,12531250408716),(12527625859718,12531250408716)⟩,⟨(6666228683019,6675890539165),(6666228683019,6675890539165)⟩,⟨(44991448149944,45008031144606),(45024633545930,45041236909859)⟩⟩
private theorem minor310Cell4Weight20Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1305166189/10000000000 : ℝ)≤minorWeight p (225803/300000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (225803/300000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1305166189/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight20Corner0.range
    (RatInterval.point (225803/300000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight20Corner1 : MinorBoxPowers := ⟨⟨(4121149534845,4125835793649),(4121149534845,4125835793649)⟩,⟨(12527625859718,12531250408716),(12527625859718,12531250408716)⟩,⟨(12527625859718,12531250408716),(12527625859718,12531250408716)⟩,⟨(7888218779045,7894904474157),(7888218779045,7894904474157)⟩,⟨(60370320802655,60396923481469),(60411793068966,60438424193225)⟩⟩
private theorem minor310Cell4Weight20Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1305166189/10000000000 : ℝ)≤minorWeight p (225803/300000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (225803/300000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1305166189/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight20Corner1.range
    (RatInterval.point (225803/300000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight20Corner2 : MinorBoxPowers := ⟨⟨(8117638218747,8119808893135),(8117638218747,8119808893135)⟩,⟨(7840833038343,7843278553359),(7840833038343,7843278553359)⟩,⟨(12527625859718,12531250408716),(12527625859718,12531250408716)⟩,⟨(8502885334370,8507811739518),(8502885334370,8507811739518)⟩,⟨(57991341737567,58016324544625),(58019513192424,58044515043607)⟩⟩
private theorem minor310Cell4Weight20Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1305166189/10000000000 : ℝ)≤minorWeight p (280603/300000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (280603/300000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1305166189/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight20Corner2.range
    (RatInterval.point (280603/300000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight20Corner3 : MinorBoxPowers := ⟨⟨(8117638218747,8119808893135),(8117638218747,8119808893135)⟩,⟨(12527625859718,12531250408716),(12527625859718,12531250408716)⟩,⟨(12527625859718,12531250408716),(12527625859718,12531250408716)⟩,⟨(10061333476565,10061553985016),(10061333476565,10061553985016)⟩,⟨(74891860030657,74928819221117),(74927571183749,74964556754771)⟩⟩
private theorem minor310Cell4Weight20Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1305166189/10000000000 : ℝ)≤minorWeight p (280603/300000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (280603/300000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1305166189/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight20Corner3.range
    (RatInterval.point (280603/300000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight20 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(225803/300000:ℚ), (280603/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1305166189/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight20Corner0Sound p hp) (minor310Cell4Weight20Corner1Sound p hp) (minor310Cell4Weight20Corner2Sound p hp) (minor310Cell4Weight20Corner3Sound p hp)


private def minor310Cell4Weight21Corner0 : MinorBoxPowers := ⟨⟨(7840833038343,7843278553359),(7840833038343,7843278553359)⟩,⟨(7840833038343,7843278553359),(7840833038343,7843278553359)⟩,⟨(8117638218747,8119808893135),(8117638218747,8119808893135)⟩,⟨(8397644418066,8402883598146),(8397644418066,8402883598146)⟩,⟨(42882482196078,42897783206925),(42903848983354,42919162857039)⟩⟩
private theorem minor310Cell4Weight21Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (62705799/400000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (280603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (280603/300000:ℚ))
  have h0 : (((62705799/400000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (280603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight21Corner1 : MinorBoxPowers := ⟨⟨(7840833038343,7843278553359),(7840833038343,7843278553359)⟩,⟨(12527625859718,12531250408716),(12527625859718,12531250408716)⟩,⟨(8117638218747,8119808893135),(8117638218747,8119808893135)⟩,⟨(9937021297675,9937245514382),(9937021297675,9937245514382)⟩,⟨(57991341737567,58016324544625),(58019513192424,58044515043607)⟩⟩
private theorem minor310Cell4Weight21Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (62705799/400000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (280603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (280603/300000:ℚ))
  have h0 : (((62705799/400000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (280603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight21Corner2 : MinorBoxPowers := ⟨⟨(12527625859718,12531250408716),(12527625859718,12531250408716)⟩,⟨(7840833038343,7843278553359),(7840833038343,7843278553359)⟩,⟨(8117638218747,8119808893135),(8117638218747,8119808893135)⟩,⟨(9937021297675,9937245514382),(9937021297675,9937245514382)⟩,⟨(57991341737567,58016324544625),(58019513192424,58044515043607)⟩⟩
private theorem minor310Cell4Weight21Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (62705799/400000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (280603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (280603/300000:ℚ))
  have h0 : (((62705799/400000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (280603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight21Corner3 : MinorBoxPowers := ⟨⟨(12527625859718,12531250408716),(12527625859718,12531250408716)⟩,⟨(12527625859718,12531250408716),(12527625859718,12531250408716)⟩,⟨(8117638218747,8119808893135),(8117638218747,8119808893135)⟩,⟨(11751781071306,11758582211225),(11751781071306,11758582211225)⟩,⟨(74891860030657,74928819221117),(74927571183749,74964556754771)⟩⟩
private theorem minor310Cell4Weight21Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (62705799/400000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (280603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (280603/300000:ℚ))
  have h0 : (((62705799/400000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (280603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight21 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(225803/300000:ℚ), (280603/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (62705799/400000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(225803/300000:ℚ), (280603/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight21Corner0Sound p hp) (minor310Cell4Weight21Corner1Sound p hp) (minor310Cell4Weight21Corner2Sound p hp) (minor310Cell4Weight21Corner3Sound p hp)


private theorem minor310Cell4Weight22First (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (96697/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (96697/300000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (96697/300000 : ℝ)
  have h2 : (⟨(96697/300000:ℚ), (96697/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (96697/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (293654783431/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (96697/300000:ℚ) (292327886425,293654783431)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(33999858533879/5000000000000:ℚ), (34083626456061/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (67999717067758,68167252912122)) (right:=powerIntervalFromScaled (37/20:ℚ) (67999717067758,68167252912122)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(33999858533879/5000000000000:ℚ), (68460907695553/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(75887684247617/10000000000000:ℚ), (3833810830951/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(11693115457/400000000000:ℚ), (293654783431/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (96697/300000:ℚ) (292327886425,293654783431)) (right:=powerIntervalFromScaled (96697/300000:ℚ) (292327886425,293654783431)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(48128863221/400000000000:ℚ), (151232213467/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(74677826539881/10000000000000:ℚ), (15094599007699/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (74677826539881/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell4Weight22Second (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((96697/300000 : ℝ)^p+(37/20 : ℝ)^p) (96697/300000 : ℝ) := by
  let v0 : ℝ := (96697/300000 : ℝ)
  have h0 : (⟨(96697/300000:ℚ), (96697/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (96697/300000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(11693115457/400000000000:ℚ), (293654783431/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (96697/300000:ℚ) (292327886425,293654783431)) (right:=powerIntervalFromScaled (96697/300000:ℚ) (292327886425,293654783431)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(33999858533879/5000000000000:ℚ), (34083626456061/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (67999717067758,68167252912122)) (right:=powerIntervalFromScaled (37/20:ℚ) (67999717067758,68167252912122)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(68292044954183/10000000000000:ℚ), (68460907695553/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(19053480542217/2500000000000:ℚ), (3833810830951/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(48128863221/400000000000:ℚ), (151232213467/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(18751016115283/2500000000000:ℚ), (15094599007699/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (18751016115283/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell4Weight22Data : MinorBoxPowers := ⟨⟨(292327886425,293654783431),(292327886425,293654783431)⟩,⟨(292327886425,293654783431),(292327886425,293654783431)⟩,⟨(67999717067758,68167252912122),(67999717067758,68167252912122)⟩,⟨(791723453446,798927143236),(791723453446,798927143236)⟩,⟨(253562717355941,253763674898314),(254620092973606,254822148369172)⟩⟩

private theorem minor310Cell4Weight22 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (96697/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (96697/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(31508069/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (96697/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (96697/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell4Weight22First p hp y hy)
  have boundY : minorWeight p (96697/300000 : ℝ) y (37/20 : ℝ)≤minorWeight p (96697/300000 : ℝ) (96697/300000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (96697/300000 : ℝ) y,minorWeight_swap p (96697/300000 : ℝ) (96697/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(96697/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell4Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell4Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (96697/300000:ℚ)) (RatInterval.point_contains (96697/300000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell4Weight22Data.range (RatInterval.point (96697/300000:ℚ)) (RatInterval.point (96697/300000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((31508069/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell4Weight23First (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (96697/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (96697/300000 : ℝ)
  have h2 : (⟨(96697/300000:ℚ), (96697/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (96697/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(33999858533879/5000000000000:ℚ), (21789034704311/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (67999717067758,68167252912122)) (right:=powerIntervalFromScaled (43/20:ℚ) (108612107576753,108945173521555)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(33999858533879/5000000000000:ℚ), (108945173521557/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(75887684247617/10000000000000:ℚ), (7626162146509/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(11693115457/400000000000:ℚ), (293654783431/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (96697/300000:ℚ) (292327886425,293654783431)) (right:=powerIntervalFromScaled (96697/300000:ℚ) (292327886425,293654783431)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(48128863221/400000000000:ℚ), (151232213467/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(74677826539881/10000000000000:ℚ), (120815372763619/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (74677826539881/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell4Weight23Second (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((96697/300000 : ℝ)^p+(0 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (96697/300000 : ℝ)
  have h0 : (⟨(96697/300000:ℚ), (96697/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (96697/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(11693115457/400000000000:ℚ), (293654783431/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (96697/300000:ℚ) (292327886425,293654783431)) (right:=powerIntervalFromScaled (96697/300000:ℚ) (292327886425,293654783431)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(11693115457/400000000000:ℚ), (293654783433/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(260990337/8000000000:ℚ), (65778671489/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(33999858533879/5000000000000:ℚ), (34083626456061/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (67999717067758,68167252912122)) (right:=powerIntervalFromScaled (37/20:ℚ) (67999717067758,68167252912122)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(279886835450891/10000000000000:ℚ), (280849081997943/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-280522844076693/10000000000000:ℚ), (-139778971046723/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-139778971046723/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell4Weight23Data : MinorBoxPowers := ⟨⟨(292327886425,293654783431),(292327886425,293654783431)⟩,⟨(67999717067758,68167252912122),(67999717067758,68167252912122)⟩,⟨(0,2),(0,2)⟩,⟨(5604270524282,5615872472436),(5604270524282,5615872472436)⟩,⟨(251750661843898,251949740480677),(252796751703921,252996914633862)⟩⟩

private theorem minor310Cell4Weight23 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (96697/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (96697/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(223072799/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (96697/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell4Weight23First p hp y hy)
  have boundY : minorWeight p (96697/300000 : ℝ) y (0 : ℝ)≤minorWeight p (96697/300000 : ℝ) (37/20 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (96697/300000 : ℝ) y,minorWeight_swap p (96697/300000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(96697/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell4Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell4Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (96697/300000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell4Weight23Data.range (RatInterval.point (96697/300000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((223072799/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell4Weight24Corner0 : MinorBoxPowers := ⟨⟨(7570512572218,7573214410313),(7570512572218,7573214410313)⟩,⟨(7570512572218,7573214410313),(7570512572218,7573214410313)⟩,⟨(28362543525423,28400524653857),(28362543525423,28400524653857)⟩,⟨(8188760198915,8194606210546),(8188760198915,8194606210546)⟩,⟨(118067846349419,118139290136898),(118265616937873,118337228929604)⟩⟩
private theorem minor310Cell4Weight24Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (288179779/5000000000 : ℝ)≤minorWeight p (274397/300000 : ℝ) (274397/300000 : ℝ) (419197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (274397/300000:ℚ))
    (RatInterval.point_contains (274397/300000:ℚ)) (RatInterval.point_contains (419197/300000:ℚ))
  have h0 : (((288179779/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight24Corner0.range
    (RatInterval.point (274397/300000:ℚ)) (RatInterval.point (274397/300000:ℚ))
    (RatInterval.point (419197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight24Corner1 : MinorBoxPowers := ⟨⟨(7570512572218,7573214410313),(7570512572218,7573214410313)⟩,⟨(28362543525423,28400524653857),(28362543525423,28400524653857)⟩,⟨(28362543525423,28400524653857),(28362543525423,28400524653857)⟩,⟨(13149686445157,13162597986819),(13149686445157,13162597986819)⟩,⟨(227508449370274,227682708767975),(227976015957198,228150748264312)⟩⟩
private theorem minor310Cell4Weight24Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (288179779/5000000000 : ℝ)≤minorWeight p (274397/300000 : ℝ) (419197/300000 : ℝ) (419197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (274397/300000:ℚ))
    (RatInterval.point_contains (419197/300000:ℚ)) (RatInterval.point_contains (419197/300000:ℚ))
  have h0 : (((288179779/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight24Corner1.range
    (RatInterval.point (274397/300000:ℚ)) (RatInterval.point (419197/300000:ℚ))
    (RatInterval.point (419197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight24Corner2 : MinorBoxPowers := ⟨⟨(28362543525423,28400524653857),(28362543525423,28400524653857)⟩,⟨(7570512572218,7573214410313),(7570512572218,7573214410313)⟩,⟨(28362543525423,28400524653857),(28362543525423,28400524653857)⟩,⟨(13149686445157,13162597986819),(13149686445157,13162597986819)⟩,⟨(227508449370274,227682708767975),(227976015957198,228150748264312)⟩⟩
private theorem minor310Cell4Weight24Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (288179779/5000000000 : ℝ)≤minorWeight p (419197/300000 : ℝ) (274397/300000 : ℝ) (419197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (419197/300000:ℚ))
    (RatInterval.point_contains (274397/300000:ℚ)) (RatInterval.point_contains (419197/300000:ℚ))
  have h0 : (((288179779/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight24Corner2.range
    (RatInterval.point (419197/300000:ℚ)) (RatInterval.point (274397/300000:ℚ))
    (RatInterval.point (419197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight24Corner3 : MinorBoxPowers := ⟨⟨(28362543525423,28400524653857),(28362543525423,28400524653857)⟩,⟨(28362543525423,28400524653857),(28362543525423,28400524653857)⟩,⟨(28362543525423,28400524653857),(28362543525423,28400524653857)⟩,⟨(21100983886630,21157535640806),(21100983886630,21157535640806)⟩,⟨(364180059437150,364501020001833),(364999290726556,365321174446841)⟩⟩
private theorem minor310Cell4Weight24Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (288179779/5000000000 : ℝ)≤minorWeight p (419197/300000 : ℝ) (419197/300000 : ℝ) (419197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (419197/300000:ℚ))
    (RatInterval.point_contains (419197/300000:ℚ)) (RatInterval.point_contains (419197/300000:ℚ))
  have h0 : (((288179779/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight24Corner3.range
    (RatInterval.point (419197/300000:ℚ)) (RatInterval.point (419197/300000:ℚ))
    (RatInterval.point (419197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight24 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(274397/300000:ℚ), (419197/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(274397/300000:ℚ), (419197/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(274397/300000:ℚ), (419197/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (288179779/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(274397/300000:ℚ), (419197/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight24Corner0Sound p hp) (minor310Cell4Weight24Corner1Sound p hp) (minor310Cell4Weight24Corner2Sound p hp) (minor310Cell4Weight24Corner3Sound p hp)


private def minor310Cell4Weight25Corner0 : MinorBoxPowers := ⟨⟨(3843060229648,3847774889006),(3843060229648,3847774889006)⟩,⟨(7450907023068,7453718353731),(7450907023068,7453718353731)⟩,⟨(13080398271815,13084908003406),(13080398271815,13084908003406)⟩,⟨(6383165727276,6393407995212),(6383165727276,6393407995212)⟩,⟨(44636522154489,44652887671065),(44673536685691,44689924850402)⟩⟩
private theorem minor310Cell4Weight25Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1233334399/10000000000 : ℝ)≤minorWeight p (73601/100000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (73601/100000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1233334399/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight25Corner0.range
    (RatInterval.point (73601/100000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight25Corner1 : MinorBoxPowers := ⟨⟨(3843060229648,3847774889006),(3843060229648,3847774889006)⟩,⟨(13080398271815,13084908003406),(13080398271815,13084908003406)⟩,⟨(13080398271815,13084908003406),(13080398271815,13084908003406)⟩,⟨(7813172962776,7820062024888),(7813172962776,7820062024888)⟩,⟨(63272714085080,63301324084464),(63321352350112,63349996270553)⟩⟩
private theorem minor310Cell4Weight25Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1233334399/10000000000 : ℝ)≤minorWeight p (73601/100000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (73601/100000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1233334399/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight25Corner1.range
    (RatInterval.point (73601/100000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight25Corner2 : MinorBoxPowers := ⟨⟨(8577515510753,8579203036667),(8577515510753,8579203036667)⟩,⟨(7450907023068,7453718353731),(7450907023068,7453718353731)⟩,⟨(13080398271815,13084908003406),(13080398271815,13084908003406)⟩,⟨(8515396033531,8520284947421),(8515396033531,8520284947421)⟩,⟨(60135713599369,60162155494940),(60166965793097,60193429093782)⟩⟩
private theorem minor310Cell4Weight25Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1233334399/10000000000 : ℝ)≤minorWeight p (95201/100000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (95201/100000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1233334399/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight25Corner2.range
    (RatInterval.point (95201/100000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight25Corner3 : MinorBoxPowers := ⟨⟨(8577515510753,8579203036667),(8577515510753,8579203036667)⟩,⟨(13080398271815,13084908003406),(13080398271815,13084908003406)⟩,⟨(13080398271815,13084908003406),(13080398271815,13084908003406)⟩,⟨(10421539937452,10423082354298),(10421539937452,10423082354298)⟩,⟨(80920542838602,80962013156452),(80962425393643,81003927446381)⟩⟩
private theorem minor310Cell4Weight25Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1233334399/10000000000 : ℝ)≤minorWeight p (95201/100000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (95201/100000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1233334399/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight25Corner3.range
    (RatInterval.point (95201/100000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight25 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(73601/100000:ℚ), (95201/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1233334399/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight25Corner0Sound p hp) (minor310Cell4Weight25Corner1Sound p hp) (minor310Cell4Weight25Corner2Sound p hp) (minor310Cell4Weight25Corner3Sound p hp)


private def minor310Cell4Weight26Corner0 : MinorBoxPowers := ⟨⟨(7450907023068,7453718353731),(7450907023068,7453718353731)⟩,⟨(7450907023068,7453718353731),(7450907023068,7453718353731)⟩,⟨(8577515510753,8579203036667),(8577515510753,8579203036667)⟩,⟨(8095668543860,8101778912675),(8095668543860,8101778912675)⟩,⟨(41918849187832,41933572823794),(41940765544211,41955502251787)⟩⟩
private theorem minor310Cell4Weight26Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1496338559/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (95201/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (95201/100000:ℚ))
  have h0 : (((1496338559/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (95201/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight26Corner1 : MinorBoxPowers := ⟨⟨(7450907023068,7453718353731),(7450907023068,7453718353731)⟩,⟨(13080398271815,13084908003406),(13080398271815,13084908003406)⟩,⟨(8577515510753,8579203036667),(8577515510753,8579203036667)⟩,⟨(9909324195077,9909646569794),(9909324195077,9909646569794)⟩,⟨(60135713599369,60162155494940),(60166965793097,60193429093782)⟩⟩
private theorem minor310Cell4Weight26Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1496338559/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (95201/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (95201/100000:ℚ))
  have h0 : (((1496338559/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (95201/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight26Corner2 : MinorBoxPowers := ⟨⟨(13080398271815,13084908003406),(13080398271815,13084908003406)⟩,⟨(7450907023068,7453718353731),(7450907023068,7453718353731)⟩,⟨(8577515510753,8579203036667),(8577515510753,8579203036667)⟩,⟨(9909324195077,9909646569794),(9909324195077,9909646569794)⟩,⟨(60135713599369,60162155494940),(60166965793097,60193429093782)⟩⟩
private theorem minor310Cell4Weight26Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1496338559/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (95201/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (95201/100000:ℚ))
  have h0 : (((1496338559/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (95201/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight26Corner3 : MinorBoxPowers := ⟨⟨(13080398271815,13084908003406),(13080398271815,13084908003406)⟩,⟨(13080398271815,13084908003406),(13080398271815,13084908003406)⟩,⟨(8577515510753,8579203036667),(8577515510753,8579203036667)⟩,⟨(12120930007676,12129289319488),(12120930007676,12129289319488)⟩,⟨(80920542838602,80962013156452),(80962425393643,81003927446381)⟩⟩
private theorem minor310Cell4Weight26Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1496338559/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (95201/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (95201/100000:ℚ))
  have h0 : (((1496338559/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (95201/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight26 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(73601/100000:ℚ), (95201/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1496338559/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(73601/100000:ℚ), (95201/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight26Corner0Sound p hp) (minor310Cell4Weight26Corner1Sound p hp) (minor310Cell4Weight26Corner2Sound p hp) (minor310Cell4Weight26Corner3Sound p hp)


private theorem minor310Cell4Weight27First (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (35399/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (35399/100000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (35399/100000 : ℝ)
  have h2 : (⟨(35399/100000:ℚ), (35399/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35399/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (98309603581/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (35399/100000:ℚ) (391608311027,393238414324)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(64622305035869/10000000000000:ℚ), (64777283355279/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64622305035869,64777283355279)) (right:=powerIntervalFromScaled (91/50:ℚ) (64622305035869,64777283355279)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(64622305035869/10000000000000:ℚ), (65170521769603/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(72118492420029/10000000000000:ℚ), (18247746095489/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(391608311027/10000000000000:ℚ), (98309603581/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35399/100000:ℚ) (391608311027,393238414324)) (right:=powerIntervalFromScaled (35399/100000:ℚ) (391608311027,393238414324)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1611859808187/10000000000000:ℚ), (324028453403/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(35249175076507/5000000000000:ℚ), (71379124573769/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (35249175076507/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell4Weight27Second (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((35399/100000 : ℝ)^p+(91/50 : ℝ)^p) (35399/100000 : ℝ) := by
  let v0 : ℝ := (35399/100000 : ℝ)
  have h0 : (⟨(35399/100000:ℚ), (35399/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35399/100000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(391608311027/10000000000000:ℚ), (98309603581/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35399/100000:ℚ) (391608311027,393238414324)) (right:=powerIntervalFromScaled (35399/100000:ℚ) (391608311027,393238414324)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(64622305035869/10000000000000:ℚ), (64777283355279/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64622305035869,64777283355279)) (right:=powerIntervalFromScaled (91/50:ℚ) (64622305035869,64777283355279)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(4063369584181/625000000000:ℚ), (65170521769603/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14511105459027/2000000000000:ℚ), (18247746095489/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1611859808187/10000000000000:ℚ), (324028453403/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(1773384625703/250000000000:ℚ), (71379124573769/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1773384625703/250000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell4Weight27Data : MinorBoxPowers := ⟨⟨(391608311027,393238414324),(391608311027,393238414324)⟩,⟨(391608311027,393238414324),(391608311027,393238414324)⟩,⟨(64622305035869,64777283355279),(64622305035869,64777283355279)⟩,⟨(976651959546,984799677769),(976651959546,984799677769)⟩,⟨(234141487950797,234322478001913),(235093413518844,235275373317587)⟩⟩

private theorem minor310Cell4Weight27 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (35399/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (35399/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(1682401/400000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (35399/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (35399/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell4Weight27First p hp y hy)
  have boundY : minorWeight p (35399/100000 : ℝ) y (91/50 : ℝ)≤minorWeight p (35399/100000 : ℝ) (35399/100000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (35399/100000 : ℝ) y,minorWeight_swap p (35399/100000 : ℝ) (35399/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(35399/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell4Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell4Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (35399/100000:ℚ)) (RatInterval.point_contains (35399/100000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell4Weight27Data.range (RatInterval.point (35399/100000:ℚ)) (RatInterval.point (35399/100000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((1682401/400000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell4Weight28First (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (35399/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (35399/100000 : ℝ)
  have h2 : (⟨(35399/100000:ℚ), (35399/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35399/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(64622305035869/10000000000000:ℚ), (113758605601971/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64622305035869,64777283355279)) (right:=powerIntervalFromScaled (109/50:ℚ) (113404538110716,113758605601971)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(64622305035869/10000000000000:ℚ), (113758605601973/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(72118492420029/10000000000000:ℚ), (12740963827421/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(391608311027/10000000000000:ℚ), (98309603581/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35399/100000:ℚ) (391608311027,393238414324)) (right:=powerIntervalFromScaled (35399/100000:ℚ) (391608311027,393238414324)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1611859808187/10000000000000:ℚ), (324028453403/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(35249175076507/5000000000000:ℚ), (125797778466023/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (35249175076507/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell4Weight28Second (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((35399/100000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (35399/100000 : ℝ)
  have h0 : (⟨(35399/100000:ℚ), (35399/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35399/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(391608311027/10000000000000:ℚ), (98309603581/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35399/100000:ℚ) (391608311027,393238414324)) (right:=powerIntervalFromScaled (35399/100000:ℚ) (391608311027,393238414324)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(391608311027/10000000000000:ℚ), (196619207163/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(218517437553/5000000000000:ℚ), (220213512023/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(64622305035869/10000000000000:ℚ), (64777283355279/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64622305035869,64777283355279)) (right:=powerIntervalFromScaled (91/50:ℚ) (64622305035869,64777283355279)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(66496351881909/2500000000000:ℚ), (213505925939/8000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-66611343137161/2500000000000:ℚ), (-26554498050359/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-26554498050359/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell4Weight28Data : MinorBoxPowers := ⟨⟨(391608311027,393238414324),(391608311027,393238414324)⟩,⟨(64622305035869,64777283355279),(64622305035869,64777283355279)⟩,⟨(0,2),(0,2)⟩,⟨(6111528866900,6122286060379),(6111528866900,6122286060379)⟩,⟨(231792386445227,231970987484652),(232730668112562,232910222677519)⟩⟩

private theorem minor310Cell4Weight28 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (35399/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (35399/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(52825601/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (35399/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell4Weight28First p hp y hy)
  have boundY : minorWeight p (35399/100000 : ℝ) y (0 : ℝ)≤minorWeight p (35399/100000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (35399/100000 : ℝ) y,minorWeight_swap p (35399/100000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(35399/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell4Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell4Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (35399/100000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell4Weight28Data.range (RatInterval.point (35399/100000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((52825601/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell4Weight29Corner0 : MinorBoxPowers := ⟨⟨(6429333173832,6432975138526),(6429333173832,6432975138526)⟩,⟨(6429333173832,6432975138526),(6429333173832,6432975138526)⟩,⟨(31419697717518,31465907323995),(31419697717518,31465907323995)⟩,⟨(7282373958940,7290626653270),(7282373958940,7290626653270)⟩,⟨(121619883200651,121694360247318),(121866693168675,121941381932560)⟩⟩
private theorem minor310Cell4Weight29Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (497477873/10000000000 : ℝ)≤minorWeight p (86799/100000 : ℝ) (86799/100000 : ℝ) (144399/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (86799/100000:ℚ))
    (RatInterval.point_contains (86799/100000:ℚ)) (RatInterval.point_contains (144399/100000:ℚ))
  have h0 : (((497477873/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight29Corner0.range
    (RatInterval.point (86799/100000:ℚ)) (RatInterval.point (86799/100000:ℚ))
    (RatInterval.point (144399/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight29Corner1 : MinorBoxPowers := ⟨⟨(6429333173832,6432975138526),(6429333173832,6432975138526)⟩,⟨(31419697717518,31465907323995),(31419697717518,31465907323995)⟩,⟨(31419697717518,31465907323995),(31419697717518,31465907323995)⟩,⟨(12866370721269,12877998681360),(12866370721269,12877998681360)⟩,⟨(257825368507035,258030758442755),(258426004066685,258632019951943)⟩⟩
private theorem minor310Cell4Weight29Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (497477873/10000000000 : ℝ)≤minorWeight p (86799/100000 : ℝ) (144399/100000 : ℝ) (144399/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (86799/100000:ℚ))
    (RatInterval.point_contains (144399/100000:ℚ)) (RatInterval.point_contains (144399/100000:ℚ))
  have h0 : (((497477873/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight29Corner1.range
    (RatInterval.point (86799/100000:ℚ)) (RatInterval.point (144399/100000:ℚ))
    (RatInterval.point (144399/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight29Corner2 : MinorBoxPowers := ⟨⟨(31419697717518,31465907323995),(31419697717518,31465907323995)⟩,⟨(6429333173832,6432975138526),(6429333173832,6432975138526)⟩,⟨(31419697717518,31465907323995),(31419697717518,31465907323995)⟩,⟨(12866370721269,12877998681360),(12866370721269,12877998681360)⟩,⟨(257825368507035,258030758442755),(258426004066685,258632019951943)⟩⟩
private theorem minor310Cell4Weight29Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (497477873/10000000000 : ℝ)≤minorWeight p (144399/100000 : ℝ) (86799/100000 : ℝ) (144399/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (144399/100000:ℚ))
    (RatInterval.point_contains (86799/100000:ℚ)) (RatInterval.point_contains (144399/100000:ℚ))
  have h0 : (((497477873/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight29Corner2.range
    (RatInterval.point (144399/100000:ℚ)) (RatInterval.point (86799/100000:ℚ))
    (RatInterval.point (144399/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight29Corner3 : MinorBoxPowers := ⟨⟨(31419697717518,31465907323995),(31419697717518,31465907323995)⟩,⟨(31419697717518,31465907323995),(31419697717518,31465907323995)⟩,⟨(31419697717518,31465907323995),(31419697717518,31465907323995)⟩,⟨(22706346574878,22773185086636),(22706346574878,22773185086636)⟩,⟨(432476528455977,432875911573255),(433545041626317,433945673887609)⟩⟩
private theorem minor310Cell4Weight29Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (497477873/10000000000 : ℝ)≤minorWeight p (144399/100000 : ℝ) (144399/100000 : ℝ) (144399/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (144399/100000:ℚ))
    (RatInterval.point_contains (144399/100000:ℚ)) (RatInterval.point_contains (144399/100000:ℚ))
  have h0 : (((497477873/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight29Corner3.range
    (RatInterval.point (144399/100000:ℚ)) (RatInterval.point (144399/100000:ℚ))
    (RatInterval.point (144399/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight29 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(86799/100000:ℚ), (144399/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(86799/100000:ℚ), (144399/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(86799/100000:ℚ), (144399/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (497477873/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(86799/100000:ℚ), (144399/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight29Corner0Sound p hp) (minor310Cell4Weight29Corner1Sound p hp) (minor310Cell4Weight29Corner2Sound p hp) (minor310Cell4Weight29Corner3Sound p hp)


private def minor310Cell4Weight30Corner0 : MinorBoxPowers := ⟨⟨(3578005599514,3582723323642),(3578005599514,3582723323642)⟩,⟨(7074371626815,7077511407711),(7074371626815,7077511407711)⟩,⟨(13649503628531,13654956074312),(13649503628531,13654956074312)⟩,⟨(6106753209957,6117519076859),(6106753209957,6117519076859)⟩,⟨(44413866051928,44430095490608),(44454717379803,44470971764608)⟩⟩
private theorem minor310Cell4Weight30Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (581566257/5000000000 : ℝ)≤minorWeight p (215803/300000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (215803/300000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((581566257/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight30Corner0.range
    (RatInterval.point (215803/300000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight30Corner1 : MinorBoxPowers := ⟨⟨(3578005599514,3582723323642),(3578005599514,3582723323642)⟩,⟨(13649503628531,13654956074312),(13649503628531,13654956074312)⟩,⟨(13649503628531,13654956074312),(13649503628531,13654956074312)⟩,⟨(7732756259256,7739860392645),(7732756259256,7739860392645)⟩,⟨(66394899348320,66425705098378),(66451314800378,66482160562300)⟩⟩
private theorem minor310Cell4Weight30Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (581566257/5000000000 : ℝ)≤minorWeight p (215803/300000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (215803/300000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((581566257/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight30Corner1.range
    (RatInterval.point (215803/300000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight30Corner2 : MinorBoxPowers := ⟨⟨(9054781535657,9055934260990),(9054781535657,9055934260990)⟩,⟨(7074371626815,7077511407711),(7074371626815,7077511407711)⟩,⟨(13649503628531,13654956074312),(13649503628531,13654956074312)⟩,⟨(8522403626876,8527271512259),(8522403626876,8527271512259)⟩,⟨(62477344597367,62505401200059),(62511677909417,62539758349255)⟩⟩
private theorem minor310Cell4Weight30Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (581566257/5000000000 : ℝ)≤minorWeight p (290603/300000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (290603/300000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((581566257/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight30Corner2.range
    (RatInterval.point (290603/300000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight30Corner3 : MinorBoxPowers := ⟨⟨(9054781535657,9055934260990),(9054781535657,9055934260990)⟩,⟨(13649503628531,13654956074312),(13649503628531,13654956074312)⟩,⟨(13649503628531,13654956074312),(13649503628531,13654956074312)⟩,⟨(10788669427236,10791605248137),(10788669427236,10791605248137)⟩,⟨(87338427285288,87384820923863),(87387072078194,87433503486176)⟩⟩
private theorem minor310Cell4Weight30Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (581566257/5000000000 : ℝ)≤minorWeight p (290603/300000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (290603/300000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((581566257/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight30Corner3.range
    (RatInterval.point (290603/300000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight30 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(215803/300000:ℚ), (290603/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (581566257/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight30Corner0Sound p hp) (minor310Cell4Weight30Corner1Sound p hp) (minor310Cell4Weight30Corner2Sound p hp) (minor310Cell4Weight30Corner3Sound p hp)


private def minor310Cell4Weight31Corner0 : MinorBoxPowers := ⟨⟨(7074371626815,7077511407711),(7074371626815,7077511407711)⟩,⟨(7074371626815,7077511407711),(7074371626815,7077511407711)⟩,⟨(9054781535657,9055934260990),(9054781535657,9055934260990)⟩,⟨(7799802376353,7806727402724),(7799802376353,7806727402724)⟩,⟨(41095360011455,41109594541275),(41117464416016,41131712022121)⟩⟩
private theorem minor310Cell4Weight31Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1429245137/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (290603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (290603/300000:ℚ))
  have h0 : (((1429245137/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (290603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight31Corner1 : MinorBoxPowers := ⟨⟨(7074371626815,7077511407711),(7074371626815,7077511407711)⟩,⟨(13649503628531,13654956074312),(13649503628531,13654956074312)⟩,⟨(9054781535657,9055934260990),(9054781535657,9055934260990)⟩,⟨(9876601947556,9877039934225),(9876601947556,9877039934225)⟩,⟨(62477344597367,62505401200059),(62511677909417,62539758349255)⟩⟩
private theorem minor310Cell4Weight31Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1429245137/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (290603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (290603/300000:ℚ))
  have h0 : (((1429245137/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (290603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight31Corner2 : MinorBoxPowers := ⟨⟨(13649503628531,13654956074312),(13649503628531,13654956074312)⟩,⟨(7074371626815,7077511407711),(7074371626815,7077511407711)⟩,⟨(9054781535657,9055934260990),(9054781535657,9055934260990)⟩,⟨(9876601947556,9877039934225),(9876601947556,9877039934225)⟩,⟨(62477344597367,62505401200059),(62511677909417,62539758349255)⟩⟩
private theorem minor310Cell4Weight31Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1429245137/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (290603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (290603/300000:ℚ))
  have h0 : (((1429245137/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (290603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight31Corner3 : MinorBoxPowers := ⟨⟨(13649503628531,13654956074312),(13649503628531,13654956074312)⟩,⟨(13649503628531,13654956074312),(13649503628531,13654956074312)⟩,⟨(9054781535657,9055934260990),(9054781535657,9055934260990)⟩,⟨(12496390975329,12506376613621),(12496390975329,12506376613621)⟩,⟨(87338427285288,87384820923863),(87387072078194,87433503486176)⟩⟩
private theorem minor310Cell4Weight31Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1429245137/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (290603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (290603/300000:ℚ))
  have h0 : (((1429245137/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (290603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight31 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(215803/300000:ℚ), (290603/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1429245137/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(215803/300000:ℚ), (290603/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight31Corner0Sound p hp) (minor310Cell4Weight31Corner1Sound p hp) (minor310Cell4Weight31Corner2Sound p hp) (minor310Cell4Weight31Corner3Sound p hp)


private theorem minor310Cell4Weight32First (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (115697/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (115697/300000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (115697/300000 : ℝ)
  have h2 : (⟨(115697/300000:ℚ), (115697/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (115697/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (4108580631/80000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (115697/300000:ℚ) (511618960308,513572578875)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(61360663145397/10000000000000:ℚ), (61503730218619/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61360663145397,61503730218619)) (right:=powerIntervalFromScaled (179/100:ℚ) (61360663145397,61503730218619)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(61360663145397/10000000000000:ℚ), (31008651398747/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(68478500070263/10000000000000:ℚ), (34729689566597/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(127904740077/2500000000000:ℚ), (4108580631/80000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (115697/300000:ℚ) (511618960308,513572578875)) (right:=powerIntervalFromScaled (115697/300000:ℚ) (511618960308,513572578875)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2105823640627/10000000000000:ℚ), (423183804993/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(33181290522649/5000000000000:ℚ), (67353555492567/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (33181290522649/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell4Weight32Second (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((115697/300000 : ℝ)^p+(179/100 : ℝ)^p) (115697/300000 : ℝ) := by
  let v0 : ℝ := (115697/300000 : ℝ)
  have h0 : (⟨(115697/300000:ℚ), (115697/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (115697/300000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(127904740077/2500000000000:ℚ), (4108580631/80000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (115697/300000:ℚ) (511618960308,513572578875)) (right:=powerIntervalFromScaled (115697/300000:ℚ) (511618960308,513572578875)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(61360663145397/10000000000000:ℚ), (61503730218619/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61360663145397,61503730218619)) (right:=powerIntervalFromScaled (179/100:ℚ) (61360663145397,61503730218619)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(12374456421141/2000000000000:ℚ), (31008651398747/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(34524733414983/5000000000000:ℚ), (34729689566597/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2105823640627/10000000000000:ℚ), (423183804993/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(66933547805001/10000000000000:ℚ), (67353555492567/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (66933547805001/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell4Weight32Data : MinorBoxPowers := ⟨⟨(511618960308,513572578875),(511618960308,513572578875)⟩,⟨(511618960308,513572578875),(511618960308,513572578875)⟩,⟨(61360663145397,61503730218619),(61360663145397,61503730218619)⟩,⟨(1183286442967,1192340462227),(1183286442967,1192340462227)⟩,⟨(216265375518155,216428335494153),(217121571854006,217285387365782)⟩⟩

private theorem minor310Cell4Weight32 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (115697/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (115697/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(13783303/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (115697/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (115697/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell4Weight32First p hp y hy)
  have boundY : minorWeight p (115697/300000 : ℝ) y (179/100 : ℝ)≤minorWeight p (115697/300000 : ℝ) (115697/300000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (115697/300000 : ℝ) y,minorWeight_swap p (115697/300000 : ℝ) (115697/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(115697/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell4Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell4Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (115697/300000:ℚ)) (RatInterval.point_contains (115697/300000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell4Weight32Data.range (RatInterval.point (115697/300000:ℚ)) (RatInterval.point (115697/300000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((13783303/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell4Weight33First (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (115697/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (115697/300000 : ℝ)
  have h2 : (⟨(115697/300000:ℚ), (115697/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (115697/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(61360663145397/10000000000000:ℚ), (2967863362443/250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61360663145397,61503730218619)) (right:=powerIntervalFromScaled (221/100:ℚ) (118338572134258,118714534497720)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(61360663145397/10000000000000:ℚ), (59357267248861/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(68478500070263/10000000000000:ℚ), (132960278637449/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(127904740077/2500000000000:ℚ), (4108580631/80000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (115697/300000:ℚ) (511618960308,513572578875)) (right:=powerIntervalFromScaled (115697/300000:ℚ) (511618960308,513572578875)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2105823640627/10000000000000:ℚ), (423183804993/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(33181290522649/5000000000000:ℚ), (65427227498411/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (33181290522649/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell4Weight33Second (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((115697/300000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (115697/300000 : ℝ)
  have h0 : (⟨(115697/300000:ℚ), (115697/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (115697/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(127904740077/2500000000000:ℚ), (4108580631/80000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (115697/300000:ℚ) (511618960308,513572578875)) (right:=powerIntervalFromScaled (115697/300000:ℚ) (511618960308,513572578875)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(127904740077/2500000000000:ℚ), (513572578877/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(570966759703/10000000000000:ℚ), (575201288343/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(61360663145397/10000000000000:ℚ), (61503730218619/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61360663145397,61503730218619)) (right:=powerIntervalFromScaled (179/100:ℚ) (61360663145397,61503730218619)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(126280244753227/5000000000000:ℚ), (253395368500711/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-15801525108813/625000000000:ℚ), (-251985288218111/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-251985288218111/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell4Weight33Data : MinorBoxPowers := ⟨⟨(511618960308,513572578875),(511618960308,513572578875)⟩,⟨(61360663145397,61503730218619),(61360663145397,61503730218619)⟩,⟨(0,2),(0,2)⟩,⟨(6602985431858,6612780748475),(6602985431858,6612780748475)⟩,⟨(213295629607688,213455628593446),(214135730571269,214296566158490)⟩⟩

private theorem minor310Cell4Weight33 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (115697/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (115697/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(310028891/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (115697/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell4Weight33First p hp y hy)
  have boundY : minorWeight p (115697/300000 : ℝ) y (0 : ℝ)≤minorWeight p (115697/300000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (115697/300000 : ℝ) y,minorWeight_swap p (115697/300000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(115697/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell4Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell4Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (115697/300000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell4Weight33Data.range (RatInterval.point (115697/300000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((310028891/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell4Weight34Corner0 : MinorBoxPowers := ⟨⟨(5411082837302,5415344950930),(5411082837302,5415344950930)⟩,⟨(5411082837302,5415344950930),(5411082837302,5415344950930)⟩,⟨(34693225972076,34748670695338),(34693225972076,34748670695338)⟩,⟨(6434454301288,6444594665712),(6434454301288,6444594665712)⟩,⟨(127378932985651,127458381722991),(127679669387082,127759379525137)⟩⟩
private theorem minor310Cell4Weight34Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (53234443/1250000000 : ℝ)≤minorWeight p (246397/300000 : ℝ) (246397/300000 : ℝ) (447197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (246397/300000:ℚ))
    (RatInterval.point_contains (246397/300000:ℚ)) (RatInterval.point_contains (447197/300000:ℚ))
  have h0 : (((53234443/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight34Corner0.range
    (RatInterval.point (246397/300000:ℚ)) (RatInterval.point (246397/300000:ℚ))
    (RatInterval.point (447197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight34Corner1 : MinorBoxPowers := ⟨⟨(5411082837302,5415344950930),(5411082837302,5415344950930)⟩,⟨(34693225972076,34748670695338),(34693225972076,34748670695338)⟩,⟨(34693225972076,34748670695338),(34693225972076,34748670695338)⟩,⟨(12533929141885,12544079631921),(12533929141885,12544079631921)⟩,⟨(293307343884179,293550274238331),(294065926147451,294309671071274)⟩⟩
private theorem minor310Cell4Weight34Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (53234443/1250000000 : ℝ)≤minorWeight p (246397/300000 : ℝ) (447197/300000 : ℝ) (447197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (246397/300000:ℚ))
    (RatInterval.point_contains (447197/300000:ℚ)) (RatInterval.point_contains (447197/300000:ℚ))
  have h0 : (((53234443/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight34Corner1.range
    (RatInterval.point (246397/300000:ℚ)) (RatInterval.point (447197/300000:ℚ))
    (RatInterval.point (447197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight34Corner2 : MinorBoxPowers := ⟨⟨(34693225972076,34748670695338),(34693225972076,34748670695338)⟩,⟨(5411082837302,5415344950930),(5411082837302,5415344950930)⟩,⟨(34693225972076,34748670695338),(34693225972076,34748670695338)⟩,⟨(12533929141885,12544079631921),(12533929141885,12544079631921)⟩,⟨(293307343884179,293550274238331),(294065926147451,294309671071274)⟩⟩
private theorem minor310Cell4Weight34Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (53234443/1250000000 : ℝ)≤minorWeight p (447197/300000 : ℝ) (246397/300000 : ℝ) (447197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (447197/300000:ℚ))
    (RatInterval.point_contains (246397/300000:ℚ)) (RatInterval.point_contains (447197/300000:ℚ))
  have h0 : (((53234443/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight34Corner2.range
    (RatInterval.point (447197/300000:ℚ)) (RatInterval.point (246397/300000:ℚ))
    (RatInterval.point (447197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight34Corner3 : MinorBoxPowers := ⟨⟨(34693225972076,34748670695338),(34693225972076,34748670695338)⟩,⟨(34693225972076,34748670695338),(34693225972076,34748670695338)⟩,⟨(34693225972076,34748670695338),(34693225972076,34748670695338)⟩,⟨(24376921727862,24454899583390),(24376921727862,24454899583390)⟩,⟨(510780684722509,511273228239118),(512152058511586,512646261255027)⟩⟩
private theorem minor310Cell4Weight34Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (53234443/1250000000 : ℝ)≤minorWeight p (447197/300000 : ℝ) (447197/300000 : ℝ) (447197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (447197/300000:ℚ))
    (RatInterval.point_contains (447197/300000:ℚ)) (RatInterval.point_contains (447197/300000:ℚ))
  have h0 : (((53234443/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight34Corner3.range
    (RatInterval.point (447197/300000:ℚ)) (RatInterval.point (447197/300000:ℚ))
    (RatInterval.point (447197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight34 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(246397/300000:ℚ), (447197/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(246397/300000:ℚ), (447197/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(246397/300000:ℚ), (447197/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (53234443/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(246397/300000:ℚ), (447197/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight34Corner0Sound p hp) (minor310Cell4Weight34Corner1Sound p hp) (minor310Cell4Weight34Corner2Sound p hp) (minor310Cell4Weight34Corner3Sound p hp)


private def minor310Cell4Weight35Corner0 : MinorBoxPowers := ⟨⟨(3325655514946,3330352771392),(3325655514946,3330352771392)⟩,⟨(6710979885196,6714412311421),(6710979885196,6714412311421)⟩,⟨(14235192966421,14241647452086),(14235192966421,14241647452086)⟩,⟨(5836960967521,5848194881215),(5836960967521,5848194881215)⟩,⟨(44321683866797,44337857047696),(44366409273971,44382609744433)⟩⟩
private theorem minor310Cell4Weight35Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (136857159/1250000000 : ℝ)≤minorWeight p (210803/300000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (210803/300000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((136857159/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight35Corner0.range
    (RatInterval.point (210803/300000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight35Corner1 : MinorBoxPowers := ⟨⟨(3325655514946,3330352771392),(3325655514946,3330352771392)⟩,⟨(14235192966421,14241647452086),(14235192966421,14241647452086)⟩,⟨(14235192966421,14241647452086),(14235192966421,14241647452086)⟩,⟨(7646987525409,7654317760244),(7646987525409,7654317760244)⟩,⟨(69746498129013,69779701007358),(69811356732670,69844606394943)⟩⟩
private theorem minor310Cell4Weight35Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (136857159/1250000000 : ℝ)≤minorWeight p (210803/300000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (210803/300000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((136857159/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight35Corner1.range
    (RatInterval.point (210803/300000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight35Corner2 : MinorBoxPowers := ⟨⟨(9549777599665,9550341631414),(9549777599665,9550341631414)⟩,⟨(6710979885196,6714412311421),(6710979885196,6714412311421)⟩,⟨(14235192966421,14241647452086),(14235192966421,14241647452086)⟩,⟨(8523906658181,8528770030568),(8523906658181,8528770030568)⟩,⟨(65024838858408,65054676545431),(65062259689848,65092123724479)⟩⟩
private theorem minor310Cell4Weight35Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (136857159/1250000000 : ℝ)≤minorWeight p (295603/300000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (295603/300000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((136857159/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight35Corner2.range
    (RatInterval.point (295603/300000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight35Corner3 : MinorBoxPowers := ⟨⟨(9549777599665,9550341631414),(9549777599665,9550341631414)⟩,⟨(14235192966421,14241647452086),(14235192966421,14241647452086)⟩,⟨(14235192966421,14241647452086),(14235192966421,14241647452086)⟩,⟨(11162746324970,11167148152192),(11162746324970,11167148152192)⟩,⟨(94164542879846,94216299847950),(94220578007622,94272379517597)⟩⟩
private theorem minor310Cell4Weight35Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (136857159/1250000000 : ℝ)≤minorWeight p (295603/300000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (295603/300000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((136857159/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight35Corner3.range
    (RatInterval.point (295603/300000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight35 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(210803/300000:ℚ), (295603/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (136857159/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight35Corner0Sound p hp) (minor310Cell4Weight35Corner1Sound p hp) (minor310Cell4Weight35Corner2Sound p hp) (minor310Cell4Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell4Weight36Corner0 : MinorBoxPowers := ⟨⟨(6710979885196,6714412311421),(6710979885196,6714412311421)⟩,⟨(6710979885196,6714412311421),(6710979885196,6714412311421)⟩,⟨(9549777599665,9550341631414),(9549777599665,9550341631414)⟩,⟨(7510021591549,7517705771102),(7510021591549,7517705771102)⟩,⟨(40408415171656,40422244786969),(40430359360557,40444201866693)⟩⟩
private theorem minor310Cell4Weight36Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1366061203/10000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (295603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (295603/300000:ℚ))
  have h0 : (((1366061203/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (295603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight36Corner1 : MinorBoxPowers := ⟨⟨(6710979885196,6714412311421),(6710979885196,6714412311421)⟩,⟨(14235192966421,14241647452086),(14235192966421,14241647452086)⟩,⟨(9549777599665,9550341631414),(9549777599665,9550341631414)⟩,⟨(9838859938533,9839430793400),(9838859938533,9839430793400)⟩,⟨(65024838858408,65054676545431),(65062259689848,65092123724479)⟩⟩
private theorem minor310Cell4Weight36Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1366061203/10000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (295603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (295603/300000:ℚ))
  have h0 : (((1366061203/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (295603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight36Corner2 : MinorBoxPowers := ⟨⟨(14235192966421,14241647452086),(14235192966421,14241647452086)⟩,⟨(6710979885196,6714412311421),(6710979885196,6714412311421)⟩,⟨(9549777599665,9550341631414),(9549777599665,9550341631414)⟩,⟨(9838859938533,9839430793400),(9838859938533,9839430793400)⟩,⟨(65024838858408,65054676545431),(65062259689848,65092123724479)⟩⟩
private theorem minor310Cell4Weight36Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1366061203/10000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (295603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (295603/300000:ℚ))
  have h0 : (((1366061203/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (295603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight36Corner3 : MinorBoxPowers := ⟨⟨(14235192966421,14241647452086),(14235192966421,14241647452086)⟩,⟨(14235192966421,14241647452086),(14235192966421,14241647452086)⟩,⟨(9549777599665,9550341631414),(9549777599665,9550341631414)⟩,⟨(12878184021279,12889865056982),(12878184021279,12889865056982)⟩,⟨(94164542879846,94216299847950),(94220578007622,94272379517597)⟩⟩
private theorem minor310Cell4Weight36Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1366061203/10000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (295603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (295603/300000:ℚ))
  have h0 : (((1366061203/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (295603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight36 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(210803/300000:ℚ), (295603/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1366061203/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(210803/300000:ℚ), (295603/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight36Corner0Sound p hp) (minor310Cell4Weight36Corner1Sound p hp) (minor310Cell4Weight36Corner2Sound p hp) (minor310Cell4Weight36Corner3Sound p hp)


private theorem minor310Cell4Weight37First (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (125197/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (125197/300000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (125197/300000 : ℝ)
  have h2 : (⟨(125197/300000:ℚ), (125197/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (125197/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (656739037723/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (125197/300000:ℚ) (654447364252,656739037723)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(29106331895949/5000000000000:ℚ), (14586111605911/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58212663791898,58344446423644)) (right:=powerIntervalFromScaled (44/25:ℚ) (58212663791898,58344446423644)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(29106331895949/5000000000000:ℚ), (59001185461367/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(32482666395879/5000000000000:ℚ), (16520331929183/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(163611841063/2500000000000:ℚ), (656739037723/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (125197/300000:ℚ) (654447364252,656739037723)) (right:=powerIntervalFromScaled (125197/300000:ℚ) (654447364252,656739037723)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2693705351261/10000000000000:ℚ), (2705764835419/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(62259567956339/10000000000000:ℚ), (63387622365471/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (62259567956339/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell4Weight37Second (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((125197/300000 : ℝ)^p+(44/25 : ℝ)^p) (125197/300000 : ℝ) := by
  let v0 : ℝ := (125197/300000 : ℝ)
  have h0 : (⟨(125197/300000:ℚ), (125197/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (125197/300000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(163611841063/2500000000000:ℚ), (656739037723/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (125197/300000:ℚ) (654447364252,656739037723)) (right:=powerIntervalFromScaled (125197/300000:ℚ) (654447364252,656739037723)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(29106331895949/5000000000000:ℚ), (14586111605911/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58212663791898,58344446423644)) (right:=powerIntervalFromScaled (44/25:ℚ) (58212663791898,58344446423644)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1177342223123/200000000000:ℚ), (59001185461367/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(65695696050263/10000000000000:ℚ), (16520331929183/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2693705351261/10000000000000:ℚ), (2705764835419/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(15747482803711/2500000000000:ℚ), (63387622365471/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (15747482803711/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell4Weight37Data : MinorBoxPowers := ⟨⟨(654447364252,656739037723),(654447364252,656739037723)⟩,⟨(654447364252,656739037723),(654447364252,656739037723)⟩,⟨(58212663791898,58344446423644),(58212663791898,58344446423644)⟩,⟨(1412078288165,1421984930940),(1412078288165,1421984930940)⟩,⟨(199865029739054,200011766514442),(200634472749607,200781963480012)⟩⟩

private theorem minor310Cell4Weight37 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (125197/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (125197/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(71147261/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (125197/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (125197/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell4Weight37First p hp y hy)
  have boundY : minorWeight p (125197/300000 : ℝ) y (44/25 : ℝ)≤minorWeight p (125197/300000 : ℝ) (125197/300000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (125197/300000 : ℝ) y,minorWeight_swap p (125197/300000 : ℝ) (125197/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(125197/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell4Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell4Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (125197/300000:ℚ)) (RatInterval.point_contains (125197/300000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell4Weight37Data.range (RatInterval.point (125197/300000:ℚ)) (RatInterval.point (125197/300000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((71147261/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell4Weight38First (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (125197/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (125197/300000 : ℝ)
  have h2 : (⟨(125197/300000:ℚ), (125197/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (125197/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(29106331895949/5000000000000:ℚ), (24763031657577/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58212663791898,58344446423644)) (right:=powerIntervalFromScaled (56/25:ℚ) (123416386086062,123815158287885)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(29106331895949/5000000000000:ℚ), (123815158287887/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(32482666395879/5000000000000:ℚ), (69336488641217/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(163611841063/2500000000000:ℚ), (656739037723/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (125197/300000:ℚ) (654447364252,656739037723)) (right:=powerIntervalFromScaled (125197/300000:ℚ) (654447364252,656739037723)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2693705351261/10000000000000:ℚ), (2705764835419/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(62259567956339/10000000000000:ℚ), (135979271931173/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (62259567956339/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell4Weight38Second (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((125197/300000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (125197/300000 : ℝ)
  have h0 : (⟨(125197/300000:ℚ), (125197/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (125197/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(163611841063/2500000000000:ℚ), (656739037723/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (125197/300000:ℚ) (654447364252,656739037723)) (right:=powerIntervalFromScaled (125197/300000:ℚ) (654447364252,656739037723)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(163611841063/2500000000000:ℚ), (26269561509/400000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(146072651701/2000000000000:ℚ), (183886930563/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(29106331895949/5000000000000:ℚ), (14586111605911/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58212663791898,58344446423644)) (right:=powerIntervalFromScaled (44/25:ℚ) (58212663791898,58344446423644)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(59900831041863/2500000000000:ℚ), (120189559632707/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-239648756006909/10000000000000:ℚ), (-597169441113/25000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-597169441113/25000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell4Weight38Data : MinorBoxPowers := ⟨⟨(654447364252,656739037723),(654447364252,656739037723)⟩,⟨(58212663791898,58344446423644),(58212663791898,58344446423644)⟩,⟨(0,2),(0,2)⟩,⟨(7077886200232,7086627975478),(7077886200232,7086627975478)⟩,⟨(196188981205474,196332126003588),(196939831521837,197083708635557)⟩⟩

private theorem minor310Cell4Weight38 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (125197/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (125197/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(361214373/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (125197/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell4Weight38First p hp y hy)
  have boundY : minorWeight p (125197/300000 : ℝ) y (0 : ℝ)≤minorWeight p (125197/300000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (125197/300000 : ℝ) y,minorWeight_swap p (125197/300000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(125197/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell4Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell4Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (125197/300000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell4Weight38Data.range (RatInterval.point (125197/300000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((361214373/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell4Weight39Corner0 : MinorBoxPowers := ⟨⟨(4508383999554,4512990951172),(4508383999554,4512990951172)⟩,⟨(4508383999554,4512990951172),(4508383999554,4512990951172)⟩,⟨(38190946529364,38256698032764),(38190946529364,38256698032764)⟩,⟨(5644230595265,5655771751858),(5644230595265,5655771751858)⟩,⟨(135431233551278,135517740181370),(135792536168474,135879362288801)⟩⟩
private theorem minor310Cell4Weight39Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (11310959/312500000 : ℝ)≤minorWeight p (232397/300000 : ℝ) (232397/300000 : ℝ) (461197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (232397/300000:ℚ))
    (RatInterval.point_contains (232397/300000:ℚ)) (RatInterval.point_contains (461197/300000:ℚ))
  have h0 : (((11310959/312500000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight39Corner0.range
    (RatInterval.point (232397/300000:ℚ)) (RatInterval.point (232397/300000:ℚ))
    (RatInterval.point (461197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight39Corner1 : MinorBoxPowers := ⟨⟨(4508383999554,4512990951172),(4508383999554,4512990951172)⟩,⟨(38190946529364,38256698032764),(38190946529364,38256698032764)⟩,⟨(38190946529364,38256698032764),(38190946529364,38256698032764)⟩,⟨(12152787989850,12161283688451),(12152787989850,12161283688451)⟩,⟨(334523543562019,334811398291383),(335469211272118,335758111994454)⟩⟩
private theorem minor310Cell4Weight39Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (11310959/312500000 : ℝ)≤minorWeight p (232397/300000 : ℝ) (461197/300000 : ℝ) (461197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (232397/300000:ℚ))
    (RatInterval.point_contains (461197/300000:ℚ)) (RatInterval.point_contains (461197/300000:ℚ))
  have h0 : (((11310959/312500000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight39Corner1.range
    (RatInterval.point (232397/300000:ℚ)) (RatInterval.point (461197/300000:ℚ))
    (RatInterval.point (461197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight39Corner2 : MinorBoxPowers := ⟨⟨(38190946529364,38256698032764),(38190946529364,38256698032764)⟩,⟨(4508383999554,4512990951172),(4508383999554,4512990951172)⟩,⟨(38190946529364,38256698032764),(38190946529364,38256698032764)⟩,⟨(12152787989850,12161283688451),(12152787989850,12161283688451)⟩,⟨(334523543562019,334811398291383),(335469211272118,335758111994454)⟩⟩
private theorem minor310Cell4Weight39Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (11310959/312500000 : ℝ)≤minorWeight p (461197/300000 : ℝ) (232397/300000 : ℝ) (461197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (461197/300000:ℚ))
    (RatInterval.point_contains (232397/300000:ℚ)) (RatInterval.point_contains (461197/300000:ℚ))
  have h0 : (((11310959/312500000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight39Corner2.range
    (RatInterval.point (461197/300000:ℚ)) (RatInterval.point (232397/300000:ℚ))
    (RatInterval.point (461197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight39Corner3 : MinorBoxPowers := ⟨⟨(38190946529364,38256698032764),(38190946529364,38256698032764)⟩,⟨(38190946529364,38256698032764),(38190946529364,38256698032764)⟩,⟨(38190946529364,38256698032764),(38190946529364,38256698032764)⟩,⟨(26113192399922,26203185439483),(26113192399922,26203185439483)⟩,⟨(600175617916367,600778107208713),(601911609649456,602516268056269)⟩⟩
private theorem minor310Cell4Weight39Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (11310959/312500000 : ℝ)≤minorWeight p (461197/300000 : ℝ) (461197/300000 : ℝ) (461197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (461197/300000:ℚ))
    (RatInterval.point_contains (461197/300000:ℚ)) (RatInterval.point_contains (461197/300000:ℚ))
  have h0 : (((11310959/312500000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight39Corner3.range
    (RatInterval.point (461197/300000:ℚ)) (RatInterval.point (461197/300000:ℚ))
    (RatInterval.point (461197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight39 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(232397/300000:ℚ), (461197/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(232397/300000:ℚ), (461197/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(232397/300000:ℚ), (461197/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (11310959/312500000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(232397/300000:ℚ), (461197/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight39Corner0Sound p hp) (minor310Cell4Weight39Corner1Sound p hp) (minor310Cell4Weight39Corner2Sound p hp) (minor310Cell4Weight39Corner3Sound p hp)


private def minor310Cell4Weight40Corner0 : MinorBoxPowers := ⟨⟨(3085680763182,3090335787469),(3085680763182,3090335787469)⟩,⟨(6360485330051,6364176137657),(6360485330051,6364176137657)⟩,⟨(14837717717673,14845235379592),(14837717717673,14845235379592)⟩,⟨(5573758407131,5585406089870),(5573758407131,5585406089870)⟩,⟨(44358653104766,44374848841946),(44407319104025,44423544545625)⟩⟩
private theorem minor310Cell4Weight40Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (4114991/40000000 : ℝ)≤minorWeight p (68601/100000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (68601/100000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((4114991/40000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight40Corner0.range
    (RatInterval.point (68601/100000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight40Corner1 : MinorBoxPowers := ⟨⟨(3085680763182,3090335787469),(3085680763182,3090335787469)⟩,⟨(14837717717673,14845235379592),(14837717717673,14845235379592)⟩,⟨(14837717717673,14845235379592),(14837717717673,14845235379592)⟩,⟨(7555887185263,7563453822831),(7555887185263,7563453822831)⟩,⟨(73337529007875,73373344055907),(73411554256760,73447423612886)⟩⟩
private theorem minor310Cell4Weight40Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (4114991/40000000 : ℝ)≤minorWeight p (68601/100000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (68601/100000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((4114991/40000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight40Corner1.range
    (RatInterval.point (68601/100000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight40Corner2 : MinorBoxPowers := ⟨⟨(10062764890702,10062845714459),(10062764890702,10062845714459)⟩,⟨(6360485330051,6364176137657),(6360485330051,6364176137657)⟩,⟨(14837717717673,14845235379592),(14837717717673,14845235379592)⟩,⟨(8519904815326,8524780201540),(8519904815326,8524780201540)⟩,⟨(67787022066096,67818818568593),(67828130830469,67859956696727)⟩⟩
private theorem minor310Cell4Weight40Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (4114991/40000000 : ℝ)≤minorWeight p (100201/100000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (100201/100000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((4114991/40000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight40Corner2.range
    (RatInterval.point (100201/100000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight40Corner3 : MinorBoxPowers := ⟨⟨(10062764890702,10062845714459),(10062764890702,10062845714459)⟩,⟨(14837717717673,14845235379592),(14837717717673,14845235379592)⟩,⟨(14837717717673,14845235379592),(14837717717673,14845235379592)⟩,⟨(11543794733395,11549736266186),(11543794733395,11549736266186)⟩,⟨(101418210191727,101475799332439),(101482995308201,101540637125439)⟩⟩
private theorem minor310Cell4Weight40Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (4114991/40000000 : ℝ)≤minorWeight p (100201/100000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (100201/100000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((4114991/40000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight40Corner3.range
    (RatInterval.point (100201/100000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight40 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(68601/100000:ℚ), (100201/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (4114991/40000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight40Corner0Sound p hp) (minor310Cell4Weight40Corner1Sound p hp) (minor310Cell4Weight40Corner2Sound p hp) (minor310Cell4Weight40Corner3Sound p hp)


private def minor310Cell4Weight41Corner0 : MinorBoxPowers := ⟨⟨(6360485330051,6364176137657),(6360485330051,6364176137657)⟩,⟨(6360485330051,6364176137657),(6360485330051,6364176137657)⟩,⟨(10062764890702,10062845714459),(10062764890702,10062845714459)⟩,⟨(7226301553601,7234690418764),(7226301553601,7234690418764)⟩,⟨(39854681725749,39868187029067),(39876602393838,39890120500020)⟩⟩
private theorem minor310Cell4Weight41Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (653252203/5000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (100201/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (100201/100000:ℚ))
  have h0 : (((653252203/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (100201/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight41Corner1 : MinorBoxPowers := ⟨⟨(6360485330051,6364176137657),(6360485330051,6364176137657)⟩,⟨(14837717717673,14845235379592),(14837717717673,14845235379592)⟩,⟨(10062764890702,10062845714459),(10062764890702,10062845714459)⟩,⟨(9796104408803,9796825159059),(9796104408803,9796825159059)⟩,⟨(67787022066096,67818818568593),(67828130830469,67859956696727)⟩⟩
private theorem minor310Cell4Weight41Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (653252203/5000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (100201/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (100201/100000:ℚ))
  have h0 : (((653252203/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (100201/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight41Corner2 : MinorBoxPowers := ⟨⟨(14837717717673,14845235379592),(14837717717673,14845235379592)⟩,⟨(6360485330051,6364176137657),(6360485330051,6364176137657)⟩,⟨(10062764890702,10062845714459),(10062764890702,10062845714459)⟩,⟨(9796104408803,9796825159059),(9796104408803,9796825159059)⟩,⟨(67787022066096,67818818568593),(67828130830469,67859956696727)⟩⟩
private theorem minor310Cell4Weight41Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (653252203/5000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (100201/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (100201/100000:ℚ))
  have h0 : (((653252203/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (100201/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight41Corner3 : MinorBoxPowers := ⟨⟨(14837717717673,14845235379592),(14837717717673,14845235379592)⟩,⟨(14837717717673,14845235379592),(14837717717673,14845235379592)⟩,⟨(10062764890702,10062845714459),(10062764890702,10062845714459)⟩,⟨(13266328984613,13279775397746),(13266328984613,13279775397746)⟩,⟨(101418210191727,101475799332439),(101482995308201,101540637125439)⟩⟩
private theorem minor310Cell4Weight41Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (653252203/5000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (100201/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (100201/100000:ℚ))
  have h0 : (((653252203/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (100201/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight41 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(68601/100000:ℚ), (100201/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (653252203/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(68601/100000:ℚ), (100201/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight41Corner0Sound p hp) (minor310Cell4Weight41Corner1Sound p hp) (minor310Cell4Weight41Corner2Sound p hp) (minor310Cell4Weight41Corner3Sound p hp)


private theorem minor310Cell4Weight42First (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (44899/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (44899/100000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (44899/100000 : ℝ)
  have h2 : (⟨(44899/100000:ℚ), (44899/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44899/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (824839516071/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (44899/100000:ℚ) (822201766349,824839516071)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(55176183503609/10000000000000:ℚ), (55297289206029/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55176183503609,55297289206029)) (right:=powerIntervalFromScaled (173/100:ℚ) (55176183503609,55297289206029)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(55176183503609/10000000000000:ℚ), (561221287221/100000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(61576620790027/10000000000000:ℚ), (3928549010547/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(822201766349/10000000000000:ℚ), (824839516071/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44899/100000:ℚ) (822201766349,824839516071)) (right:=powerIntervalFromScaled (44899/100000:ℚ) (822201766349,824839516071)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(846045617573/2500000000000:ℚ), (3398338806213/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(29089140991907/5000000000000:ℚ), (2973630084923/500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (29089140991907/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell4Weight42Second (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((44899/100000 : ℝ)^p+(173/100 : ℝ)^p) (44899/100000 : ℝ) := by
  let v0 : ℝ := (44899/100000 : ℝ)
  have h0 : (⟨(44899/100000:ℚ), (44899/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44899/100000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(822201766349/10000000000000:ℚ), (824839516071/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44899/100000:ℚ) (822201766349,824839516071)) (right:=powerIntervalFromScaled (44899/100000:ℚ) (822201766349,824839516071)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(55176183503609/10000000000000:ℚ), (55297289206029/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55176183503609,55297289206029)) (right:=powerIntervalFromScaled (173/100:ℚ) (55176183503609,55297289206029)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(27999192634979/5000000000000:ℚ), (561221287221/100000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(62494197961273/10000000000000:ℚ), (3928549010547/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(846045617573/2500000000000:ℚ), (3398338806213/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(2954792957753/500000000000:ℚ), (2973630084923/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (2954792957753/500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell4Weight42Data : MinorBoxPowers := ⟨⟨(822201766349,824839516071),(822201766349,824839516071)⟩,⟨(822201766349,824839516071),(822201766349,824839516071)⟩,⟨(55176183503609,55297289206029),(55176183503609,55297289206029)⟩,⟨(1663451477980,1674141814998),(1663451477980,1674141814998)⟩,⟨(184872469491858,185004664069189),(185563420211330,185696278606848)⟩⟩

private theorem minor310Cell4Weight42 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (44899/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (44899/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(45278289/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (44899/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (44899/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell4Weight42First p hp y hy)
  have boundY : minorWeight p (44899/100000 : ℝ) y (173/100 : ℝ)≤minorWeight p (44899/100000 : ℝ) (44899/100000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (44899/100000 : ℝ) y,minorWeight_swap p (44899/100000 : ℝ) (44899/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(44899/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell4Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell4Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (44899/100000:ℚ)) (RatInterval.point_contains (44899/100000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell4Weight42Data.range (RatInterval.point (44899/100000:ℚ)) (RatInterval.point (44899/100000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((45278289/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell4Weight43First (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (44899/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (44899/100000 : ℝ)
  have h2 : (⟨(44899/100000:ℚ), (44899/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44899/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(55176183503609/10000000000000:ℚ), (129062678635251/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55176183503609,55297289206029)) (right:=powerIntervalFromScaled (227/100:ℚ) (128640159834854,129062678635251)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(55176183503609/10000000000000:ℚ), (129062678635253/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(61576620790027/10000000000000:ℚ), (36137550017871/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(822201766349/10000000000000:ℚ), (824839516071/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44899/100000:ℚ) (822201766349,824839516071)) (right:=powerIntervalFromScaled (44899/100000:ℚ) (822201766349,824839516071)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(846045617573/2500000000000:ℚ), (3398338806213/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(29089140991907/5000000000000:ℚ), (17645752200149/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (29089140991907/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell4Weight43Second (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((44899/100000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (44899/100000 : ℝ)
  have h0 : (⟨(44899/100000:ℚ), (44899/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44899/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(822201766349/10000000000000:ℚ), (824839516071/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44899/100000:ℚ) (822201766349,824839516071)) (right:=powerIntervalFromScaled (44899/100000:ℚ) (822201766349,824839516071)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(822201766349/10000000000000:ℚ), (824839516073/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(183515434249/2000000000000:ℚ), (461910129001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(55176183503609/10000000000000:ℚ), (55297289206029/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55176183503609,55297289206029)) (right:=powerIntervalFromScaled (173/100:ℚ) (55176183503609,55297289206029)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(113552585650427/5000000000000:ℚ), (5695620788221/250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-45381450871519/2000000000000:ℚ), (-56545337760713/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-56545337760713/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell4Weight43Data : MinorBoxPowers := ⟨⟨(822201766349,824839516071),(822201766349,824839516071)⟩,⟨(55176183503609,55297289206029),(55176183503609,55297289206029)⟩,⟨(0,2),(0,2)⟩,⟨(7535580335338,7543199136963),(7535580335338,7543199136963)⟩,⟨(180402826193333,180530742049846),(181072689206617,181201244598612)⟩⟩

private theorem minor310Cell4Weight43 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (44899/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (44899/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(209065437/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (44899/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell4Weight43First p hp y hy)
  have boundY : minorWeight p (44899/100000 : ℝ) y (0 : ℝ)≤minorWeight p (44899/100000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (44899/100000 : ℝ) y,minorWeight_swap p (44899/100000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(44899/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell4Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell4Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (44899/100000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell4Weight43Data.range (RatInterval.point (44899/100000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((209065437/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell4Weight44Corner0 : MinorBoxPowers := ⟨⟨(3713909277653,3718628462316),(3713909277653,3718628462316)⟩,⟨(3713909277653,3718628462316),(3713909277653,3718628462316)⟩,⟨(41920706081784,41997902281017),(41920706081784,41997902281017)⟩,⟨(4910898144633,4923386419239),(4910898144633,4923386419239)⟩,⟨(145901529296866,145997387907767),(146331863557256,146428110575669)⟩⟩
private theorem minor310Cell4Weight44Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (3056187/100000000 : ℝ)≤minorWeight p (72799/100000 : ℝ) (72799/100000 : ℝ) (158399/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (72799/100000:ℚ))
    (RatInterval.point_contains (72799/100000:ℚ)) (RatInterval.point_contains (158399/100000:ℚ))
  have h0 : (((3056187/100000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight44Corner0.range
    (RatInterval.point (72799/100000:ℚ)) (RatInterval.point (72799/100000:ℚ))
    (RatInterval.point (158399/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight44Corner1 : MinorBoxPowers := ⟨⟨(3713909277653,3718628462316),(3713909277653,3718628462316)⟩,⟨(41920706081784,41997902281017),(41920706081784,41997902281017)⟩,⟨(41920706081784,41997902281017),(41920706081784,41997902281017)⟩,⟨(11723456590680,11730139881060),(11723456590680,11730139881060)⟩,⟨(382088320674843,382429562619545),(383254918434286,383597488819303)⟩⟩
private theorem minor310Cell4Weight44Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (3056187/100000000 : ℝ)≤minorWeight p (72799/100000 : ℝ) (158399/100000 : ℝ) (158399/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (72799/100000:ℚ))
    (RatInterval.point_contains (158399/100000:ℚ)) (RatInterval.point_contains (158399/100000:ℚ))
  have h0 : (((3056187/100000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight44Corner1.range
    (RatInterval.point (72799/100000:ℚ)) (RatInterval.point (158399/100000:ℚ))
    (RatInterval.point (158399/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight44Corner2 : MinorBoxPowers := ⟨⟨(41920706081784,41997902281017),(41920706081784,41997902281017)⟩,⟨(3713909277653,3718628462316),(3713909277653,3718628462316)⟩,⟨(41920706081784,41997902281017),(41920706081784,41997902281017)⟩,⟨(11723456590680,11730139881060),(11723456590680,11730139881060)⟩,⟨(382088320674843,382429562619545),(383254918434286,383597488819303)⟩⟩
private theorem minor310Cell4Weight44Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (3056187/100000000 : ℝ)≤minorWeight p (158399/100000 : ℝ) (72799/100000 : ℝ) (158399/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (158399/100000:ℚ))
    (RatInterval.point_contains (72799/100000:ℚ)) (RatInterval.point_contains (158399/100000:ℚ))
  have h0 : (((3056187/100000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight44Corner2.range
    (RatInterval.point (158399/100000:ℚ)) (RatInterval.point (72799/100000:ℚ))
    (RatInterval.point (158399/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight44Corner3 : MinorBoxPowers := ⟨⟨(41920706081784,41997902281017),(41920706081784,41997902281017)⟩,⟨(41920706081784,41997902281017),(41920706081784,41997902281017)⟩,⟨(41920706081784,41997902281017),(41920706081784,41997902281017)⟩,⟨(27915630163939,28018537053050),(27915630163939,28018537053050)⟩,⟨(701822787798571,702554250597283),(703994171064495,704728430404730)⟩⟩
private theorem minor310Cell4Weight44Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (3056187/100000000 : ℝ)≤minorWeight p (158399/100000 : ℝ) (158399/100000 : ℝ) (158399/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (158399/100000:ℚ))
    (RatInterval.point_contains (158399/100000:ℚ)) (RatInterval.point_contains (158399/100000:ℚ))
  have h0 : (((3056187/100000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight44Corner3.range
    (RatInterval.point (158399/100000:ℚ)) (RatInterval.point (158399/100000:ℚ))
    (RatInterval.point (158399/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight44 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(72799/100000:ℚ), (158399/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(72799/100000:ℚ), (158399/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(72799/100000:ℚ), (158399/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (3056187/100000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(72799/100000:ℚ), (158399/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight44Corner0Sound p hp) (minor310Cell4Weight44Corner1Sound p hp) (minor310Cell4Weight44Corner2Sound p hp) (minor310Cell4Weight44Corner3Sound p hp)


private def minor310Cell4Weight45Corner0 : MinorBoxPowers := ⟨⟨(2857753067313,2862345826931),(2857753067313,2862345826931)⟩,⟨(6022641996890,6026558443068),(6022641996890,6026558443068)⟩,⟨(15457329705419,15465973507040),(15457329705419,15465973507040)⟩,⟨(5317114492819,5329122955466),(5317114492819,5329122955466)⟩,⟨(44523913967006,44540210628148),(44576616055872,44592944933566)⟩⟩
private theorem minor310Cell4Weight45Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (30155933/312500000 : ℝ)≤minorWeight p (200803/300000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (200803/300000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((30155933/312500000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight45Corner0.range
    (RatInterval.point (200803/300000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight45Corner1 : MinorBoxPowers := ⟨⟨(2857753067313,2862345826931),(2857753067313,2862345826931)⟩,⟨(15457329705419,15465973507040),(15457329705419,15465973507040)⟩,⟨(15457329705419,15465973507040),(15457329705419,15465973507040)⟩,⟨(7459477295530,7467289851430),(7459477295530,7467289851430)⟩,⟨(77178400340650,77217056985503),(77262376114117,77301095419204)⟩⟩
private theorem minor310Cell4Weight45Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (30155933/312500000 : ℝ)≤minorWeight p (200803/300000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (200803/300000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((30155933/312500000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight45Corner1.range
    (RatInterval.point (200803/300000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight45Corner2 : MinorBoxPowers := ⟨⟨(10593544448948,10594328586678),(10593544448948,10594328586678)⟩,⟨(6022641996890,6026558443068),(6022641996890,6026558443068)⟩,⟨(15457329705419,15465973507040),(15457329705419,15465973507040)⟩,⟨(8510398929506,8515302826251),(8510398929506,8515302826251)⟩,⟨(70771504991421,70805448950733),(70820952232962,70854932035147)⟩⟩
private theorem minor310Cell4Weight45Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (30155933/312500000 : ℝ)≤minorWeight p (305603/300000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (305603/300000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((30155933/312500000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight45Corner2.range
    (RatInterval.point (305603/300000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight45Corner3 : MinorBoxPowers := ⟨⟨(10593544448948,10594328586678),(10593544448948,10594328586678)⟩,⟨(15457329705419,15465973507040),(15457329705419,15465973507040)⟩,⟨(15457329705419,15465973507040),(15457329705419,15465973507040)⟩,⟨(11931838485934,11939394511122),(11931838485934,11939394511122)⟩,⟨(109117323122178,109181241699541),(109197103159372,109261088038096)⟩⟩
private theorem minor310Cell4Weight45Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (30155933/312500000 : ℝ)≤minorWeight p (305603/300000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (305603/300000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((30155933/312500000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight45Corner3.range
    (RatInterval.point (305603/300000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight45 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(200803/300000:ℚ), (305603/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (30155933/312500000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight45Corner0Sound p hp) (minor310Cell4Weight45Corner1Sound p hp) (minor310Cell4Weight45Corner2Sound p hp) (minor310Cell4Weight45Corner3Sound p hp)


private def minor310Cell4Weight46Corner0 : MinorBoxPowers := ⟨⟨(6022641996890,6026558443068),(6022641996890,6026558443068)⟩,⟨(6022641996890,6026558443068),(6022641996890,6026558443068)⟩,⟨(10593544448948,10594328586678),(10593544448948,10594328586678)⟩,⟨(6948617305389,6957657435655),(6948617305389,6957657435655)⟩,⟨(39429988947203,39443246792200),(39455192207463,39468464706611)⟩⟩
private theorem minor310Cell4Weight46Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (250058749/2000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (305603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (305603/300000:ℚ))
  have h0 : (((250058749/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (305603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight46Corner1 : MinorBoxPowers := ⟨⟨(6022641996890,6026558443068),(6022641996890,6026558443068)⟩,⟨(15457329705419,15465973507040),(15457329705419,15465973507040)⟩,⟨(10593544448948,10594328586678),(10593544448948,10594328586678)⟩,⟨(9748342469375,9749229881383),(9748342469375,9749229881383)⟩,⟨(70771504991421,70805448950733),(70820952232962,70854932035147)⟩⟩
private theorem minor310Cell4Weight46Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (250058749/2000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (305603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (305603/300000:ℚ))
  have h0 : (((250058749/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (305603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight46Corner2 : MinorBoxPowers := ⟨⟨(15457329705419,15465973507040),(15457329705419,15465973507040)⟩,⟨(6022641996890,6026558443068),(6022641996890,6026558443068)⟩,⟨(10593544448948,10594328586678),(10593544448948,10594328586678)⟩,⟨(9748342469375,9749229881383),(9748342469375,9749229881383)⟩,⟨(70771504991421,70805448950733),(70820952232962,70854932035147)⟩⟩
private theorem minor310Cell4Weight46Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (250058749/2000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (305603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (305603/300000:ℚ))
  have h0 : (((250058749/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (305603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight46Corner3 : MinorBoxPowers := ⟨⟨(15457329705419,15465973507040),(15457329705419,15465973507040)⟩,⟨(15457329705419,15465973507040),(15457329705419,15465973507040)⟩,⟨(10593544448948,10594328586678),(10593544448948,10594328586678)⟩,⟨(13660845501384,13676128173952),(13660845501384,13676128173952)⟩,⟨(109117323122178,109181241699541),(109197103159372,109261088038096)⟩⟩
private theorem minor310Cell4Weight46Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (250058749/2000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (305603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (305603/300000:ℚ))
  have h0 : (((250058749/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (305603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight46 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(200803/300000:ℚ), (305603/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (250058749/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(200803/300000:ℚ), (305603/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight46Corner0Sound p hp) (minor310Cell4Weight46Corner1Sound p hp) (minor310Cell4Weight46Corner2Sound p hp) (minor310Cell4Weight46Corner3Sound p hp)


private theorem minor310Cell4Weight47First (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (144197/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (144197/300000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (144197/300000 : ℝ)
  have h2 : (⟨(144197/300000:ℚ), (144197/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (144197/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1019994353297/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (144197/300000:ℚ) (1017009728680,1019994353297)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(52249103003673/10000000000000:ℚ), (13090030045071/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52249103003673,52360120180284)) (right:=powerIntervalFromScaled (17/10:ℚ) (52249103003673,52360120180284)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(52249103003673/10000000000000:ℚ), (53380114533581/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(58309998952099/10000000000000:ℚ), (59785728277611/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(25425243217/250000000000:ℚ), (1019994353297/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (144197/300000:ℚ) (1017009728680,1019994353297)) (right:=powerIntervalFromScaled (144197/300000:ℚ) (1017009728680,1019994353297)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2093006021623/5000000000000:ℚ), (131324272987/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(10821524443303/2000000000000:ℚ), (11119943246873/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (10821524443303/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell4Weight47Second (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((144197/300000 : ℝ)^p+(17/10 : ℝ)^p) (144197/300000 : ℝ) := by
  let v0 : ℝ := (144197/300000 : ℝ)
  have h0 : (⟨(144197/300000:ℚ), (144197/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (144197/300000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(25425243217/250000000000:ℚ), (1019994353297/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (144197/300000:ℚ) (1017009728680,1019994353297)) (right:=powerIntervalFromScaled (144197/300000:ℚ) (1017009728680,1019994353297)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(52249103003673/10000000000000:ℚ), (13090030045071/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52249103003673,52360120180284)) (right:=powerIntervalFromScaled (17/10:ℚ) (52249103003673,52360120180284)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(53266112732353/10000000000000:ℚ), (53380114533581/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(11888996361861/2000000000000:ℚ), (59785728277611/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2093006021623/5000000000000:ℚ), (131324272987/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(55242605073721/10000000000000:ℚ), (11119943246873/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (55242605073721/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell4Weight47Data : MinorBoxPowers := ⟨⟨(1017009728680,1019994353297),(1017009728680,1019994353297)⟩,⟨(1017009728680,1019994353297),(1017009728680,1019994353297)⟩,⟨(52249103003673,52360120180284),(52249103003673,52360120180284)⟩,⟨(1937806166155,1949196638515),(1937806166155,1949196638515)⟩,⟨(171221334156222,171340546685620),(171841369458885,171961166001180)⟩⟩

private theorem minor310Cell4Weight47 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (144197/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (144197/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(56920379/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (144197/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (144197/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell4Weight47First p hp y hy)
  have boundY : minorWeight p (144197/300000 : ℝ) y (17/10 : ℝ)≤minorWeight p (144197/300000 : ℝ) (144197/300000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (144197/300000 : ℝ) y,minorWeight_swap p (144197/300000 : ℝ) (144197/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(144197/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell4Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell4Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (144197/300000:ℚ)) (RatInterval.point_contains (144197/300000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell4Weight47Data.range (RatInterval.point (144197/300000:ℚ)) (RatInterval.point (144197/300000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((56920379/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell4Weight48First (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (144197/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (144197/300000 : ℝ)
  have h2 : (⟨(144197/300000:ℚ), (144197/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (144197/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(52249103003673/10000000000000:ℚ), (67229650372013/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52249103003673,52360120180284)) (right:=powerIntervalFromScaled (23/10:ℚ) (134012076638759,134459300744026)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(52249103003673/10000000000000:ℚ), (33614825186007/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(58309998952099/10000000000000:ℚ), (4706075526041/312500000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(25425243217/250000000000:ℚ), (1019994353297/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (144197/300000:ℚ) (1017009728680,1019994353297)) (right:=powerIntervalFromScaled (144197/300000:ℚ) (1017009728680,1019994353297)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2093006021623/5000000000000:ℚ), (131324272987/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(10821524443303/2000000000000:ℚ), (73204202395033/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (10821524443303/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell4Weight48Second (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((144197/300000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (144197/300000 : ℝ)
  have h0 : (⟨(144197/300000:ℚ), (144197/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (144197/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(25425243217/250000000000:ℚ), (1019994353297/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (144197/300000:ℚ) (1017009728680,1019994353297)) (right:=powerIntervalFromScaled (144197/300000:ℚ) (1017009728680,1019994353297)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(25425243217/250000000000:ℚ), (1019994353299/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(567491428603/5000000000000:ℚ), (228478735139/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(52249103003673/10000000000000:ℚ), (13090030045071/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52249103003673,52360120180284)) (right:=powerIntervalFromScaled (17/10:ℚ) (52249103003673,52360120180284)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(107528653981559/5000000000000:ℚ), (215723695142771/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-42917742457113/2000000000000:ℚ), (-213914914287423/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-213914914287423/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell4Weight48Data : MinorBoxPowers := ⟨⟨(1017009728680,1019994353297),(1017009728680,1019994353297)⟩,⟨(52249103003673,52360120180284),(52249103003673,52360120180284)⟩,⟨(0,2),(0,2)⟩,⟨(7975500722244,7981946694591),(7975500722244,7981946694591)⟩,⟨(165869393080690,165983587709037),(166465896121253,166580647949472)⟩⟩

private theorem minor310Cell4Weight48 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (144197/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (144197/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(24060939/500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (144197/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell4Weight48First p hp y hy)
  have boundY : minorWeight p (144197/300000 : ℝ) y (0 : ℝ)≤minorWeight p (144197/300000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (144197/300000 : ℝ) y,minorWeight_swap p (144197/300000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(144197/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell4Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell4Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (144197/300000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell4Weight48Data.range (RatInterval.point (144197/300000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((24060939/500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell4Weight49Corner0 : MinorBoxPowers := ⟨⟨(3020384125446,3025023591604),(3020384125446,3025023591604)⟩,⟨(3020384125446,3025023591604),(3020384125446,3025023591604)⟩,⟨(45890379008559,45980225269944),(45890379008559,45980225269944)⟩,⟨(4233614481180,4246630571604),(4233614481180,4246630571604)⟩,⟨(158948948035923,159056717162879),(159458707614840,159566947561017)⟩⟩
private theorem minor310Cell4Weight49Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (64120383/2500000000 : ℝ)≤minorWeight p (204397/300000 : ℝ) (204397/300000 : ℝ) (489197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (204397/300000:ℚ))
    (RatInterval.point_contains (204397/300000:ℚ)) (RatInterval.point_contains (489197/300000:ℚ))
  have h0 : (((64120383/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight49Corner0.range
    (RatInterval.point (204397/300000:ℚ)) (RatInterval.point (204397/300000:ℚ))
    (RatInterval.point (489197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight49Corner1 : MinorBoxPowers := ⟨⟨(3020384125446,3025023591604),(3020384125446,3025023591604)⟩,⟨(45890379008559,45980225269944),(45890379008559,45980225269944)⟩,⟨(45890379008559,45980225269944),(45890379008559,45980225269944)⟩,⟨(11246537218808,11251273660509),(11246537218808,11251273660509)⟩,⟨(436660558060478,437064836194789),(438087111214149,438493060567310)⟩⟩
private theorem minor310Cell4Weight49Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (64120383/2500000000 : ℝ)≤minorWeight p (204397/300000 : ℝ) (489197/300000 : ℝ) (489197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (204397/300000:ℚ))
    (RatInterval.point_contains (489197/300000:ℚ)) (RatInterval.point_contains (489197/300000:ℚ))
  have h0 : (((64120383/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight49Corner1.range
    (RatInterval.point (204397/300000:ℚ)) (RatInterval.point (489197/300000:ℚ))
    (RatInterval.point (489197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight49Corner2 : MinorBoxPowers := ⟨⟨(45890379008559,45980225269944),(45890379008559,45980225269944)⟩,⟨(3020384125446,3025023591604),(3020384125446,3025023591604)⟩,⟨(45890379008559,45980225269944),(45890379008559,45980225269944)⟩,⟨(11246537218808,11251273660509),(11246537218808,11251273660509)⟩,⟨(436660558060478,437064836194789),(438087111214149,438493060567310)⟩⟩
private theorem minor310Cell4Weight49Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (64120383/2500000000 : ℝ)≤minorWeight p (489197/300000 : ℝ) (204397/300000 : ℝ) (489197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (489197/300000:ℚ))
    (RatInterval.point_contains (204397/300000:ℚ)) (RatInterval.point_contains (489197/300000:ℚ))
  have h0 : (((64120383/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight49Corner2.range
    (RatInterval.point (489197/300000:ℚ)) (RatInterval.point (204397/300000:ℚ))
    (RatInterval.point (489197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight49Corner3 : MinorBoxPowers := ⟨⟨(45890379008559,45980225269944),(45890379008559,45980225269944)⟩,⟨(45890379008559,45980225269944),(45890379008559,45980225269944)⟩,⟨(45890379008559,45980225269944),(45890379008559,45980225269944)⟩,⟨(29784695720856,29901437541449),(29784695720856,29901437541449)⟩,⟨(816965057540216,817846969519097),(819652509317611,820537982723251)⟩⟩
private theorem minor310Cell4Weight49Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (64120383/2500000000 : ℝ)≤minorWeight p (489197/300000 : ℝ) (489197/300000 : ℝ) (489197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (489197/300000:ℚ))
    (RatInterval.point_contains (489197/300000:ℚ)) (RatInterval.point_contains (489197/300000:ℚ))
  have h0 : (((64120383/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight49Corner3.range
    (RatInterval.point (489197/300000:ℚ)) (RatInterval.point (489197/300000:ℚ))
    (RatInterval.point (489197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight49 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(204397/300000:ℚ), (489197/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(204397/300000:ℚ), (489197/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(204397/300000:ℚ), (489197/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (64120383/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(204397/300000:ℚ), (489197/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight49Corner0Sound p hp) (minor310Cell4Weight49Corner1Sound p hp) (minor310Cell4Weight49Corner2Sound p hp) (minor310Cell4Weight49Corner3Sound p hp)


private def minor310Cell4Weight50Corner0 : MinorBoxPowers := ⟨⟨(2641545106269,2646057263982),(2641545106269,2646057263982)⟩,⟨(5697204432571,5701315275567),(5697204432571,5701315275567)⟩,⟨(16094281139160,16104115887245),(16094281139160,16104115887245)⟩,⟨(5066997731009,5079315287622),(5066997731009,5079315287622)⟩,⟨(44817057483547,44833533535586),(44873920041166,44890430945120)⟩⟩
private theorem minor310Cell4Weight50Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (451860641/5000000000 : ℝ)≤minorWeight p (195803/300000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (195803/300000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((451860641/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight50Corner0.range
    (RatInterval.point (195803/300000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight50Corner1 : MinorBoxPowers := ⟨⟨(2641545106269,2646057263982),(2641545106269,2646057263982)⟩,⟨(16094281139160,16104115887245),(16094281139160,16104115887245)⟩,⟨(16094281139160,16104115887245),(16094281139160,16104115887245)⟩,⟨(7357781618539,7365848763607),(7357781618539,7365848763607)⟩,⟨(81279903326464,81321646108425),(81374676846141,81416491549589)⟩⟩
private theorem minor310Cell4Weight50Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (451860641/5000000000 : ℝ)≤minorWeight p (195803/300000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (195803/300000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((451860641/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight50Corner1.range
    (RatInterval.point (195803/300000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight50Corner2 : MinorBoxPowers := ⟨⟨(11143021373730,11144569607749),(11143021373730,11144569607749)⟩,⟨(5697204432571,5701315275567),(5697204432571,5701315275567)⟩,⟨(16094281139160,16104115887245),(16094281139160,16104115887245)⟩,⟨(8495390977339,8500339809709),(8495390977339,8500339809709)⟩,⟨(73990423622546,74026718291827),(74048878754541,74085216434490)⟩⟩
private theorem minor310Cell4Weight50Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (451860641/5000000000 : ℝ)≤minorWeight p (310603/300000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (310603/300000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((451860641/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight50Corner2.range
    (RatInterval.point (310603/300000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight50Corner3 : MinorBoxPowers := ⟨⟨(11143021373730,11144569607749),(11143021373730,11144569607749)⟩,⟨(16094281139160,16104115887245),(16094281139160,16104115887245)⟩,⟨(16094281139160,16104115887245),(16094281139160,16104115887245)⟩,⟨(12326901153419,12336147536212),(12326901153419,12336147536212)⟩,⟨(117285166665382,117355945580652),(117381611712962,117452472487528)⟩⟩
private theorem minor310Cell4Weight50Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (451860641/5000000000 : ℝ)≤minorWeight p (310603/300000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (310603/300000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((451860641/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight50Corner3.range
    (RatInterval.point (310603/300000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight50 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(195803/300000:ℚ), (310603/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (451860641/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight50Corner0Sound p hp) (minor310Cell4Weight50Corner1Sound p hp) (minor310Cell4Weight50Corner2Sound p hp) (minor310Cell4Weight50Corner3Sound p hp)


private def minor310Cell4Weight51Corner0 : MinorBoxPowers := ⟨⟨(5697204432571,5701315275567),(5697204432571,5701315275567)⟩,⟨(5697204432571,5701315275567),(5697204432571,5701315275567)⟩,⟨(11143021373730,11144569607749),(11143021373730,11144569607749)⟩,⟨(6676943558650,6686582591105),(6676943558650,6686582591105)⟩,⟨(39133906970405,39146992958314),(39162395761645,39175498261702)⟩⟩
private theorem minor310Cell4Weight51Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1197229203/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (310603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (310603/300000:ℚ))
  have h0 : (((1197229203/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (310603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight51Corner1 : MinorBoxPowers := ⟨⟨(5697204432571,5701315275567),(5697204432571,5701315275567)⟩,⟨(16094281139160,16104115887245),(16094281139160,16104115887245)⟩,⟨(11143021373730,11144569607749),(11143021373730,11144569607749)⟩,⟨(9695582116250,9696652663298),(9695582116250,9696652663298)⟩,⟨(73990423622546,74026718291827),(74048878754541,74085216434490)⟩⟩
private theorem minor310Cell4Weight51Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1197229203/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (310603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (310603/300000:ℚ))
  have h0 : (((1197229203/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (310603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight51Corner2 : MinorBoxPowers := ⟨⟨(16094281139160,16104115887245),(16094281139160,16104115887245)⟩,⟨(5697204432571,5701315275567),(5697204432571,5701315275567)⟩,⟨(11143021373730,11144569607749),(11143021373730,11144569607749)⟩,⟨(9695582116250,9696652663298),(9695582116250,9696652663298)⟩,⟨(73990423622546,74026718291827),(74048878754541,74085216434490)⟩⟩
private theorem minor310Cell4Weight51Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1197229203/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (310603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (310603/300000:ℚ))
  have h0 : (((1197229203/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (310603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight51Corner3 : MinorBoxPowers := ⟨⟨(16094281139160,16104115887245),(16094281139160,16104115887245)⟩,⟨(16094281139160,16104115887245),(16094281139160,16104115887245)⟩,⟨(11143021373730,11144569607749),(11143021373730,11144569607749)⟩,⟨(14061753009332,14078943718371),(14061753009332,14078943718371)⟩,⟨(117285166665382,117355945580652),(117381611712962,117452472487528)⟩⟩
private theorem minor310Cell4Weight51Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1197229203/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (310603/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (310603/300000:ℚ))
  have h0 : (((1197229203/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (310603/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight51 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(195803/300000:ℚ), (310603/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1197229203/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(195803/300000:ℚ), (310603/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight51Corner0Sound p hp) (minor310Cell4Weight51Corner1Sound p hp) (minor310Cell4Weight51Corner2Sound p hp) (minor310Cell4Weight51Corner3Sound p hp)


private theorem minor310Cell4Weight52First (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (153697/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (153697/300000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (153697/300000 : ℝ)
  have h2 : (⟨(153697/300000:ℚ), (153697/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (153697/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1244341333709/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (153697/300000:ℚ) (1241016923750,1244341333709)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(4942930727439/1000000000000:ℚ), (12382701351629/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49429307274390,49530805406516)) (right:=powerIntervalFromScaled (167/100:ℚ) (49429307274390,49530805406516)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(4942930727439/1000000000000:ℚ), (2031005869609/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(55163106918219/10000000000000:ℚ), (14217041087263/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(992813539/8000000000:ℚ), (1244341333709/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (153697/300000:ℚ) (1241016923750,1244341333709)) (right:=powerIntervalFromScaled (153697/300000:ℚ) (1241016923750,1244341333709)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1021605131631/2000000000000:ℚ), (2563343147441/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(50036420623337/10000000000000:ℚ), (51760138690897/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (50036420623337/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell4Weight52Second (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((153697/300000 : ℝ)^p+(167/100 : ℝ)^p) (153697/300000 : ℝ) := by
  let v0 : ℝ := (153697/300000 : ℝ)
  have h0 : (⟨(153697/300000:ℚ), (153697/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (153697/300000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(992813539/8000000000:ℚ), (1244341333709/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (153697/300000:ℚ) (1241016923750,1244341333709)) (right:=powerIntervalFromScaled (153697/300000:ℚ) (1241016923750,1244341333709)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(4942930727439/1000000000000:ℚ), (12382701351629/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49429307274390,49530805406516)) (right:=powerIntervalFromScaled (167/100:ℚ) (49429307274390,49530805406516)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(2533516209907/500000000000:ℚ), (2031005869609/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14137020451281/2500000000000:ℚ), (14217041087263/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1021605131631/2000000000000:ℚ), (2563343147441/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(25710697755121/5000000000000:ℚ), (51760138690897/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (25710697755121/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell4Weight52Data : MinorBoxPowers := ⟨⟨(1241016923750,1244341333709),(1241016923750,1244341333709)⟩,⟨(1241016923750,1244341333709),(1241016923750,1244341333709)⟩,⟨(49429307274390,49530805406516),(49429307274390,49530805406516)⟩,⟨(2235521568944,2247514546770),(2235521568944,2247514546770)⟩,⟨(158847172459105,158954847633064),(159403216044990,159511404719169)⟩⟩

private theorem minor310Cell4Weight52 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (153697/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (153697/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(141489113/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (153697/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (153697/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell4Weight52First p hp y hy)
  have boundY : minorWeight p (153697/300000 : ℝ) y (167/100 : ℝ)≤minorWeight p (153697/300000 : ℝ) (153697/300000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (153697/300000 : ℝ) y,minorWeight_swap p (153697/300000 : ℝ) (153697/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(153697/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell4Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell4Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (153697/300000:ℚ)) (RatInterval.point_contains (153697/300000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell4Weight52Data.range (RatInterval.point (153697/300000:ℚ)) (RatInterval.point (153697/300000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((141489113/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell4Weight53First (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (153697/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (153697/300000 : ℝ)
  have h2 : (⟨(153697/300000:ℚ), (153697/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (153697/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(4942930727439/1000000000000:ℚ), (140007233318619/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49429307274390,49530805406516)) (right:=powerIntervalFromScaled (233/100:ℚ) (139534323105671,140007233318619)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(4942930727439/1000000000000:ℚ), (140007233318621/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(55163106918219/10000000000000:ℚ), (19601012664607/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(992813539/8000000000:ℚ), (1244341333709/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (153697/300000:ℚ) (1241016923750,1244341333709)) (right:=powerIntervalFromScaled (153697/300000:ℚ) (1241016923750,1244341333709)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1021605131631/2000000000000:ℚ), (2563343147441/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(50036420623337/10000000000000:ℚ), (151700075658701/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (50036420623337/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell4Weight53Second (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((153697/300000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (153697/300000 : ℝ)
  have h0 : (⟨(153697/300000:ℚ), (153697/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (153697/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(992813539/8000000000:ℚ), (1244341333709/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (153697/300000:ℚ) (1241016923750,1244341333709)) (right:=powerIntervalFromScaled (153697/300000:ℚ) (1241016923750,1244341333709)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(992813539/8000000000:ℚ), (1244341333711/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(276994977381/2000000000000:ℚ), (1393662293757/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(4942930727439/1000000000000:ℚ), (12382701351629/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49429307274390,49530805406516)) (right:=powerIntervalFromScaled (167/100:ℚ) (49429307274390,49530805406516)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(203451028741389/10000000000000:ℚ), (102033459137423/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-202681943387941/10000000000000:ℚ), (-12628585402977/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-12628585402977/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell4Weight53Data : MinorBoxPowers := ⟨⟨(1241016923750,1244341333709),(1241016923750,1244341333709)⟩,⟨(49429307274390,49530805406516),(49429307274390,49530805406516)⟩,⟨(0,2),(0,2)⟩,⟨(8397149395769,8402390035998),(8397149395769,8402390035998)⟩,⟨(152522814419978,152624683126588),(153052979328819,153155332352427)⟩⟩

private theorem minor310Cell4Weight53 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (153697/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (153697/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(550893981/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (153697/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell4Weight53First p hp y hy)
  have boundY : minorWeight p (153697/300000 : ℝ) y (0 : ℝ)≤minorWeight p (153697/300000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (153697/300000 : ℝ) y,minorWeight_swap p (153697/300000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(153697/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell4Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell4Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (153697/300000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell4Weight53Data.range (RatInterval.point (153697/300000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((550893981/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell4Weight54Corner0 : MinorBoxPowers := ⟨⟨(2420589810378,2424996105008),(2420589810378,2424996105008)⟩,⟨(2420589810378,2424996105008),(2420589810378,2424996105008)⟩,⟨(50107866653016,50211636963856),(50107866653016,50211636963856)⟩,⟨(3611494983412,3624655242690),(3611494983412,3624655242690)⟩,⟨(174762862721845,174885418377620),(175364498509301,175487623855341)⟩⟩
private theorem minor310Cell4Weight54Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (102898851/5000000000 : ℝ)≤minorWeight p (190397/300000 : ℝ) (190397/300000 : ℝ) (503197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (190397/300000:ℚ))
    (RatInterval.point_contains (190397/300000:ℚ)) (RatInterval.point_contains (503197/300000:ℚ))
  have h0 : (((102898851/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight54Corner0.range
    (RatInterval.point (190397/300000:ℚ)) (RatInterval.point (190397/300000:ℚ))
    (RatInterval.point (503197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight54Corner1 : MinorBoxPowers := ⟨⟨(2420589810378,2424996105008),(2420589810378,2424996105008)⟩,⟨(50107866653016,50211636963856),(50107866653016,50211636963856)⟩,⟨(50107866653016,50211636963856),(50107866653016,50211636963856)⟩,⟨(10722737852393,10725420080090),(10722737852393,10725420080090)⟩,⟨(498943209419375,499421468570610),(500674427397872,501154771359123)⟩⟩
private theorem minor310Cell4Weight54Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (102898851/5000000000 : ℝ)≤minorWeight p (190397/300000 : ℝ) (503197/300000 : ℝ) (503197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (190397/300000:ℚ))
    (RatInterval.point_contains (503197/300000:ℚ)) (RatInterval.point_contains (503197/300000:ℚ))
  have h0 : (((102898851/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight54Corner1.range
    (RatInterval.point (190397/300000:ℚ)) (RatInterval.point (503197/300000:ℚ))
    (RatInterval.point (503197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight54Corner2 : MinorBoxPowers := ⟨⟨(50107866653016,50211636963856),(50107866653016,50211636963856)⟩,⟨(2420589810378,2424996105008),(2420589810378,2424996105008)⟩,⟨(50107866653016,50211636963856),(50107866653016,50211636963856)⟩,⟨(10722737852393,10725420080090),(10722737852393,10725420080090)⟩,⟨(498943209419375,499421468570610),(500674427397872,501154771359123)⟩⟩
private theorem minor310Cell4Weight54Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (102898851/5000000000 : ℝ)≤minorWeight p (503197/300000 : ℝ) (190397/300000 : ℝ) (503197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (503197/300000:ℚ))
    (RatInterval.point_contains (190397/300000:ℚ)) (RatInterval.point_contains (503197/300000:ℚ))
  have h0 : (((102898851/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight54Corner2.range
    (RatInterval.point (503197/300000:ℚ)) (RatInterval.point (190397/300000:ℚ))
    (RatInterval.point (503197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight54Corner3 : MinorBoxPowers := ⟨⟨(50107866653016,50211636963856),(50107866653016,50211636963856)⟩,⟨(50107866653016,50211636963856),(50107866653016,50211636963856)⟩,⟨(50107866653016,50211636963856),(50107866653016,50211636963856)⟩,⟨(31720839460000,31852359320086),(31720839460000,31852359320086)⟩,⟨(946929748497111,947986249821931),(950224786713115,951285774076492)⟩⟩
private theorem minor310Cell4Weight54Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (102898851/5000000000 : ℝ)≤minorWeight p (503197/300000 : ℝ) (503197/300000 : ℝ) (503197/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (503197/300000:ℚ))
    (RatInterval.point_contains (503197/300000:ℚ)) (RatInterval.point_contains (503197/300000:ℚ))
  have h0 : (((102898851/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight54Corner3.range
    (RatInterval.point (503197/300000:ℚ)) (RatInterval.point (503197/300000:ℚ))
    (RatInterval.point (503197/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight54 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(190397/300000:ℚ), (503197/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(190397/300000:ℚ), (503197/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(190397/300000:ℚ), (503197/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (102898851/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(190397/300000:ℚ), (503197/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight54Corner0Sound p hp) (minor310Cell4Weight54Corner1Sound p hp) (minor310Cell4Weight54Corner2Sound p hp) (minor310Cell4Weight54Corner3Sound p hp)


private def minor310Cell4Weight55Corner0 : MinorBoxPowers := ⟨⟨(2436730535741,2441145412184),(2436730535741,2441145412184)⟩,⟨(5383927703234,5388203181985),(5383927703234,5388203181985)⟩,⟨(16748824610310,16759916971002),(16748824610310,16759916971002)⟩,⟨(4823376155333,4835952438181),(4823376155333,4835952438181)⟩,⟨(45238112638383,45254847179425),(45299288960863,45316061138682)⟩⟩
private theorem minor310Cell4Weight55Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (845036697/10000000000 : ℝ)≤minorWeight p (63601/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (63601/100000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((845036697/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight55Corner0.range
    (RatInterval.point (63601/100000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight55Corner1 : MinorBoxPowers := ⟨⟨(2436730535741,2441145412184),(2436730535741,2441145412184)⟩,⟨(16748824610310,16759916971002),(16748824610310,16759916971002)⟩,⟨(16748824610310,16759916971002),(16748824610310,16759916971002)⟩,⟨(7250825703316,7259155202040),(7250825703316,7259155202040)⟩,⟨(85653205441154,85698294746382),(85759690323417,85804861807157)⟩⟩
private theorem minor310Cell4Weight55Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (845036697/10000000000 : ℝ)≤minorWeight p (63601/100000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (63601/100000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((845036697/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight55Corner1.range
    (RatInterval.point (63601/100000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight55Corner2 : MinorBoxPowers := ⟨⟨(11711537380607,11713912844002),(11711537380607,11713912844002)⟩,⟨(5383927703234,5388203181985),(5383927703234,5388203181985)⟩,⟨(16748824610310,16759916971002),(16748824610310,16759916971002)⟩,⟨(8474884085906,8479894165726),(8474884085906,8479894165726)⟩,⟨(77454400207241,77493262879082),(77522593669250,77561507282991)⟩⟩
private theorem minor310Cell4Weight55Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (845036697/10000000000 : ℝ)≤minorWeight p (105201/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (105201/100000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((845036697/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight55Corner2.range
    (RatInterval.point (105201/100000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight55Corner3 : MinorBoxPowers := ⟨⟨(11711537380607,11713912844002),(11711537380607,11713912844002)⟩,⟨(16748824610310,16759916971002),(16748824610310,16759916971002)⟩,⟨(16748824610310,16759916971002),(16748824610310,16759916971002)⟩,⟨(12729006050570,12740019725557),(12729006050570,12740019725557)⟩,⟨(125943350783955,126021554117016),(126058253570988,126136556438006)⟩⟩
private theorem minor310Cell4Weight55Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (845036697/10000000000 : ℝ)≤minorWeight p (105201/100000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (105201/100000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((845036697/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight55Corner3.range
    (RatInterval.point (105201/100000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight55 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(63601/100000:ℚ), (105201/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (845036697/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight55Corner0Sound p hp) (minor310Cell4Weight55Corner1Sound p hp) (minor310Cell4Weight55Corner2Sound p hp) (minor310Cell4Weight55Corner3Sound p hp)


private def minor310Cell4Weight56Corner0 : MinorBoxPowers := ⟨⟨(5383927703234,5388203181985),(5383927703234,5388203181985)⟩,⟨(5383927703234,5388203181985),(5383927703234,5388203181985)⟩,⟨(11711537380607,11713912844002),(11711537380607,11713912844002)⟩,⟨(6411254683619,6421441323759),(6411254683619,6421441323759)⟩,⟨(38964844413547,38977832517283),(38996650354466,39009656859557)⟩⟩
private theorem minor310Cell4Weight56Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1147095747/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (105201/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (105201/100000:ℚ))
  have h0 : (((1147095747/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (105201/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight56Corner1 : MinorBoxPowers := ⟨⟨(5383927703234,5388203181985),(5383927703234,5388203181985)⟩,⟨(16748824610310,16759916971002),(16748824610310,16759916971002)⟩,⟨(11711537380607,11713912844002),(11711537380607,11713912844002)⟩,⟨(9637832247250,9639102076756),(9637832247250,9639102076756)⟩,⟨(77454400207241,77493262879082),(77522593669250,77561507282991)⟩⟩
private theorem minor310Cell4Weight56Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1147095747/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (105201/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (105201/100000:ℚ))
  have h0 : (((1147095747/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (105201/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight56Corner2 : MinorBoxPowers := ⟨⟨(16748824610310,16759916971002),(16748824610310,16759916971002)⟩,⟨(5383927703234,5388203181985),(5383927703234,5388203181985)⟩,⟨(11711537380607,11713912844002),(11711537380607,11713912844002)⟩,⟨(9637832247250,9639102076756),(9637832247250,9639102076756)⟩,⟨(77454400207241,77493262879082),(77522593669250,77561507282991)⟩⟩
private theorem minor310Cell4Weight56Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1147095747/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (105201/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (105201/100000:ℚ))
  have h0 : (((1147095747/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (105201/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight56Corner3 : MinorBoxPowers := ⟨⟨(16748824610310,16759916971002),(16748824610310,16759916971002)⟩,⟨(16748824610310,16759916971002),(16748824610310,16759916971002)⟩,⟨(11711537380607,11713912844002),(11711537380607,11713912844002)⟩,⟨(14469070752439,14488242163189),(14469070752439,14488242163189)⟩,⟨(125943350783955,126021554117016),(126058253570988,126136556438006)⟩⟩
private theorem minor310Cell4Weight56Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (1147095747/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (105201/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (105201/100000:ℚ))
  have h0 : (((1147095747/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (105201/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight56 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(63601/100000:ℚ), (105201/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1147095747/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(63601/100000:ℚ), (105201/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight56Corner0Sound p hp) (minor310Cell4Weight56Corner1Sound p hp) (minor310Cell4Weight56Corner2Sound p hp) (minor310Cell4Weight56Corner3Sound p hp)


private theorem minor310Cell4Weight57First (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (54399/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (54399/100000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (54399/100000 : ℝ)
  have h2 : (⟨(54399/100000:ℚ), (54399/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (54399/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (750017331833/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (54399/100000:ℚ) (1496386077259,1500034663666)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(5839335702951/1250000000000:ℚ), (46807215459409/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46714685623608,46807215459409)) (right:=powerIntervalFromScaled (41/25:ℚ) (46714685623608,46807215459409)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(5839335702951/1250000000000:ℚ), (1932290004923/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(26066794577973/5000000000000:ℚ), (13526030034461/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1496386077259/10000000000000:ℚ), (750017331833/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (54399/100000:ℚ) (1496386077259,1500034663666)) (right:=powerIntervalFromScaled (54399/100000:ℚ) (1496386077259,1500034663666)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3079562546999/5000000000000:ℚ), (193129462947/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(22976723170821/5000000000000:ℚ), (23972497521923/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (22976723170821/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell4Weight57Second (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((54399/100000 : ℝ)^p+(41/25 : ℝ)^p) (54399/100000 : ℝ) := by
  let v0 : ℝ := (54399/100000 : ℝ)
  have h0 : (⟨(54399/100000:ℚ), (54399/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (54399/100000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1496386077259/10000000000000:ℚ), (750017331833/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (54399/100000:ℚ) (1496386077259,1500034663666)) (right:=powerIntervalFromScaled (54399/100000:ℚ) (1496386077259,1500034663666)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(5839335702951/1250000000000:ℚ), (46807215459409/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46714685623608,46807215459409)) (right:=powerIntervalFromScaled (41/25:ℚ) (46714685623608,46807215459409)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(48211071700867/10000000000000:ℚ), (1932290004923/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(53803556018167/10000000000000:ℚ), (13526030034461/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(3079562546999/5000000000000:ℚ), (193129462947/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(47623413203863/10000000000000:ℚ), (23972497521923/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (47623413203863/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell4Weight57Data : MinorBoxPowers := ⟨⟨(1496386077259,1500034663666),(1496386077259,1500034663666)⟩,⟨(1496386077259,1500034663666),(1496386077259,1500034663666)⟩,⟨(46714685623608,46807215459409),(46714685623608,46807215459409)⟩,⟨(2556958341370,2569442628973),(2556958341370,2569442628973)⟩,⟨(147687769665578,147785242511870),(148186122921766,148284047080814)⟩⟩

private theorem minor310Cell4Weight57 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (54399/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (54399/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(21747253/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (54399/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (54399/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell4Weight57First p hp y hy)
  have boundY : minorWeight p (54399/100000 : ℝ) y (41/25 : ℝ)≤minorWeight p (54399/100000 : ℝ) (54399/100000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (54399/100000 : ℝ) y,minorWeight_swap p (54399/100000 : ℝ) (54399/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(54399/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell4Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell4Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (54399/100000:ℚ)) (RatInterval.point_contains (54399/100000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell4Weight57Data.range (RatInterval.point (54399/100000:ℚ)) (RatInterval.point (54399/100000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((21747253/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell4Weight58First (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (54399/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (54399/100000 : ℝ)
  have h2 : (⟨(54399/100000:ℚ), (54399/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (54399/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(5839335702951/1250000000000:ℚ), (145708688523427/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46714685623608,46807215459409)) (right:=powerIntervalFromScaled (59/25:ℚ) (145209089154588,145708688523427)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(5839335702951/1250000000000:ℚ), (145708688523429/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(26066794577973/5000000000000:ℚ), (163193731146241/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1496386077259/10000000000000:ℚ), (750017331833/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (54399/100000:ℚ) (1496386077259,1500034663666)) (right:=powerIntervalFromScaled (54399/100000:ℚ) (1496386077259,1500034663666)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3079562546999/5000000000000:ℚ), (193129462947/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(22976723170821/5000000000000:ℚ), (157034606052243/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (22976723170821/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell4Weight58Second (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((54399/100000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (54399/100000 : ℝ)
  have h0 : (⟨(54399/100000:ℚ), (54399/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (54399/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(279/250:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1029/250:ℚ), (103/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1496386077259/10000000000000:ℚ), (750017331833/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (54399/100000:ℚ) (1496386077259,1500034663666)) (right:=powerIntervalFromScaled (54399/100000:ℚ) (1496386077259,1500034663666)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1496386077259/10000000000000:ℚ), (375008665917/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1669966862221/10000000000000:ℚ), (1680038823309/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(5839335702951/1250000000000:ℚ), (46807215459409/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46714685623608,46807215459409)) (right:=powerIntervalFromScaled (41/25:ℚ) (46714685623608,46807215459409)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(19227764602677/1000000000000:ℚ), (96422863846383/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-38235152166109/2000000000000:ℚ), (-190597607203461/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-190597607203461/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell4Weight58Data : MinorBoxPowers := ⟨⟨(1496386077259,1500034663666),(1496386077259,1500034663666)⟩,⟨(46714685623608,46807215459409),(46714685623608,46807215459409)⟩,⟨(0,2),(0,2)⟩,⟨(8800086398475,8804104666728),(8800086398475,8804104666728)⟩,⟨(140299199599603,140390030455107),(140769472933464,140860723751442)⟩⟩

private theorem minor310Cell4Weight58 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (54399/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (54399/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(313761757/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (54399/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell4Weight58First p hp y hy)
  have boundY : minorWeight p (54399/100000 : ℝ) y (0 : ℝ)≤minorWeight p (54399/100000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (54399/100000 : ℝ) y,minorWeight_swap p (54399/100000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(54399/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell4Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell4Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (54399/100000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell4Weight58Data.range (RatInterval.point (54399/100000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((313761757/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell4Weight59Corner0 : MinorBoxPowers := ⟨⟨(1907366773714,1911422672857),(1907366773714,1911422672857)⟩,⟨(1907366773714,1911422672857),(1907366773714,1911422672857)⟩,⟨(54581096638926,54700134751392),(54581096638926,54700134751392)⟩,⟨(3043607640919,3056565495454),(3043607640919,3056565495454)⟩,⟨(193558901460357,193699486678562),(194267073114776,194408346664510)⟩⟩
private theorem minor310Cell4Weight59Corner0Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (156557457/10000000000 : ℝ)≤minorWeight p (58799/100000 : ℝ) (58799/100000 : ℝ) (172399/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (58799/100000:ℚ))
    (RatInterval.point_contains (58799/100000:ℚ)) (RatInterval.point_contains (172399/100000:ℚ))
  have h0 : (((156557457/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight59Corner0.range
    (RatInterval.point (58799/100000:ℚ)) (RatInterval.point (58799/100000:ℚ))
    (RatInterval.point (172399/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight59Corner1 : MinorBoxPowers := ⟨⟨(1907366773714,1911422672857),(1907366773714,1911422672857)⟩,⟨(54581096638926,54700134751392),(54581096638926,54700134751392)⟩,⟨(54581096638926,54700134751392),(54581096638926,54700134751392)⟩,⟨(10152888706645,10153440877732),(10152888706645,10153440877732)⟩,⟨(569683030543445,570247623632223),(571769837126262,572337011171899)⟩⟩
private theorem minor310Cell4Weight59Corner1Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (156557457/10000000000 : ℝ)≤minorWeight p (58799/100000 : ℝ) (172399/100000 : ℝ) (172399/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (58799/100000:ℚ))
    (RatInterval.point_contains (172399/100000:ℚ)) (RatInterval.point_contains (172399/100000:ℚ))
  have h0 : (((156557457/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight59Corner1.range
    (RatInterval.point (58799/100000:ℚ)) (RatInterval.point (172399/100000:ℚ))
    (RatInterval.point (172399/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight59Corner2 : MinorBoxPowers := ⟨⟨(54581096638926,54700134751392),(54581096638926,54700134751392)⟩,⟨(1907366773714,1911422672857),(1907366773714,1911422672857)⟩,⟨(54581096638926,54700134751392),(54581096638926,54700134751392)⟩,⟨(10152888706645,10153440877732),(10152888706645,10153440877732)⟩,⟨(569683030543445,570247623632223),(571769837126262,572337011171899)⟩⟩
private theorem minor310Cell4Weight59Corner2Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (156557457/10000000000 : ℝ)≤minorWeight p (172399/100000 : ℝ) (58799/100000 : ℝ) (172399/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (172399/100000:ℚ))
    (RatInterval.point_contains (58799/100000:ℚ)) (RatInterval.point_contains (172399/100000:ℚ))
  have h0 : (((156557457/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight59Corner2.range
    (RatInterval.point (172399/100000:ℚ)) (RatInterval.point (58799/100000:ℚ))
    (RatInterval.point (172399/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell4Weight59Corner3 : MinorBoxPowers := ⟨⟨(54581096638926,54700134751392),(54581096638926,54700134751392)⟩,⟨(54581096638926,54700134751392),(54581096638926,54700134751392)⟩,⟨(54581096638926,54700134751392),(54581096638926,54700134751392)⟩,⟨(33724501975471,33871764635990),(33724501975471,33871764635990)⟩,⟨(1093131715942660,1094389838971612),(1097137688429523,1098401406624306)⟩⟩
private theorem minor310Cell4Weight59Corner3Sound (p : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p) :
    (156557457/10000000000 : ℝ)≤minorWeight p (172399/100000 : ℝ) (172399/100000 : ℝ) (172399/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell4Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (172399/100000:ℚ))
    (RatInterval.point_contains (172399/100000:ℚ)) (RatInterval.point_contains (172399/100000:ℚ))
  have h0 : (((156557457/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell4Weight59Corner3.range
    (RatInterval.point (172399/100000:ℚ)) (RatInterval.point (172399/100000:ℚ))
    (RatInterval.point (172399/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell4Weight59 (p x y z : ℝ) (hp : (⟨(779/250:ℚ), (78/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(58799/100000:ℚ), (172399/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(58799/100000:ℚ), (172399/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(58799/100000:ℚ), (172399/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (156557457/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(779/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(58799/100000:ℚ), (172399/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell4Weight59Corner0Sound p hp) (minor310Cell4Weight59Corner1Sound p hp) (minor310Cell4Weight59Corner2Sound p hp) (minor310Cell4Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((245803/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((260603/300000 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1597981147/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((245803/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((260603/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1902132453/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((34897/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((58697/300000 : ℚ) : ℝ))) (hy : (((34897/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((58697/300000 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(3765769/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((34897/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((58697/300000 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((34897/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((58697/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(34897/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(99228217/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((330397/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((363197/300000 : ℚ) : ℝ))) (hy : (((330397/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((363197/300000 : ℚ) : ℝ))) (hz : (((330397/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((363197/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (444553273/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((240803/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((265603/300000 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (305307659/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((240803/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((265603/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (226290269/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((25397/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((68197/300000 : ℚ) : ℝ))) (hy : (((25397/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((68197/300000 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(227753/200000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((25397/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((68197/300000 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((25397/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((68197/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(25397/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(15609257/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((316397/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((377197/300000 : ℚ) : ℝ))) (hy : (((316397/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((377197/300000 : ℚ) : ℝ))) (hz : (((316397/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((377197/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (793495499/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((78601/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((90201/100000 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (726111461/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((78601/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((90201/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (431063969/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((5299/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((25899/100000 : ℚ) : ℝ))) (hy : (((5299/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((25899/100000 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(8244957/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((5299/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((25899/100000 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((5299/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((25899/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(5299/100000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(153832323/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((100799/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((130399/100000 : ℚ) : ℝ))) (hy : (((100799/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((130399/100000 : ℚ) : ℝ))) (hz : (((100799/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((130399/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (711108701/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((230803/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((275603/300000 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (172283719/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((230803/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((275603/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (821748141/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((6397/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((87197/300000 : ℚ) : ℝ))) (hy : (((6397/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((87197/300000 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(23097499/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((6397/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((87197/300000 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((6397/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((87197/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(6397/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(93220603/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((288397/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((405197/300000 : ℚ) : ℝ))) (hy : (((288397/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((405197/300000 : ℚ) : ℝ))) (hz : (((288397/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((405197/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (319868677/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((225803/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((280603/300000 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1305166189/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((225803/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((280603/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (62705799/400000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((96697/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((96697/300000 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(31508069/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((96697/300000 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((96697/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(223072799/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((274397/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((419197/300000 : ℚ) : ℝ))) (hy : (((274397/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((419197/300000 : ℚ) : ℝ))) (hz : (((274397/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((419197/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (288179779/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((73601/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((95201/100000 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1233334399/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((73601/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((95201/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1496338559/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((35399/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((35399/100000 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(1682401/400000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((35399/100000 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((35399/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(52825601/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((86799/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((144399/100000 : ℚ) : ℝ))) (hy : (((86799/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((144399/100000 : ℚ) : ℝ))) (hz : (((86799/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((144399/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (497477873/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((215803/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((290603/300000 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (581566257/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((215803/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((290603/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1429245137/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((115697/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((115697/300000 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(13783303/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((115697/300000 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((115697/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(310028891/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((246397/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((447197/300000 : ℚ) : ℝ))) (hy : (((246397/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((447197/300000 : ℚ) : ℝ))) (hz : (((246397/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((447197/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (53234443/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((210803/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((295603/300000 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (136857159/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((210803/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((295603/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1366061203/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((125197/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((125197/300000 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(71147261/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((125197/300000 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((125197/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(361214373/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((232397/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((461197/300000 : ℚ) : ℝ))) (hy : (((232397/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((461197/300000 : ℚ) : ℝ))) (hz : (((232397/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((461197/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (11310959/312500000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((68601/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((100201/100000 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (4114991/40000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((68601/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((100201/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (653252203/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((44899/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((44899/100000 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(45278289/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((44899/100000 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((44899/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(209065437/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((72799/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((158399/100000 : ℚ) : ℝ))) (hy : (((72799/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((158399/100000 : ℚ) : ℝ))) (hz : (((72799/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((158399/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (3056187/100000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((200803/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((305603/300000 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (30155933/312500000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((200803/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((305603/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (250058749/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((144197/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((144197/300000 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(56920379/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((144197/300000 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((144197/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(24060939/500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((204397/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((489197/300000 : ℚ) : ℝ))) (hy : (((204397/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((489197/300000 : ℚ) : ℝ))) (hz : (((204397/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((489197/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (64120383/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((195803/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((310603/300000 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (451860641/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((195803/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((310603/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1197229203/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((153697/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((153697/300000 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(141489113/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((153697/300000 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((153697/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(550893981/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((190397/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((503197/300000 : ℚ) : ℝ))) (hy : (((190397/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((503197/300000 : ℚ) : ℝ))) (hz : (((190397/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((503197/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (102898851/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((63601/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((105201/100000 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (845036697/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((63601/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((105201/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1147095747/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((54399/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((54399/100000 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(21747253/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((54399/100000 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((54399/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(313761757/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((779/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((78/25 : ℚ) : ℝ)))
    (hx : (((58799/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((172399/100000 : ℚ) : ℝ))) (hy : (((58799/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((172399/100000 : ℚ) : ℝ))) (hz : (((58799/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((172399/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (156557457/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell4Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell4Weight59⟩

#print axioms solution
