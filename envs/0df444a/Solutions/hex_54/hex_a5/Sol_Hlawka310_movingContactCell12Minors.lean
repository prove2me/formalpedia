-- Prove2me | solution 1 for Hlawka310.movingContactCell12Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T07:54:54.508144+00:00
-- url     : https://prove2.me/submissions/9a53d340-2d42-430d-b0d6-65643000896a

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

private def minor310Cell12Weight0Corner0 : MinorBoxPowers := ⟨⟨(5191550167078,5195870917167),(5191550167078,5195870917167)⟩,⟨(9534787062603,9535363501303),(9534787062603,9535363501303)⟩,⟨(10479850831166,10480474971506),(10479850831166,10480474971506)⟩,⟨(7733652776377,7740557169506),(7733652776377,7740557169506)⟩,⟨(47366442725787,47384099028100),(47383899055677,47401566050249)⟩⟩
private theorem minor310Cell12Weight0Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (1587477701/10000000000 : ℝ)≤minorWeight p (243667/300000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (243667/300000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1587477701/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight0Corner0.range
    (RatInterval.point (243667/300000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight0Corner1 : MinorBoxPowers := ⟨⟨(5191550167078,5195870917167),(5191550167078,5195870917167)⟩,⟨(10479850831166,10480474971506),(10479850831166,10480474971506)⟩,⟨(10479850831166,10480474971506),(10479850831166,10480474971506)⟩,⟨(8005620750518,8011806402617),(8005620750518,8011806402617)⟩,⟨(50392216992762,50411749186649),(50410271905921,50429815426752)⟩⟩
private theorem minor310Cell12Weight0Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (1587477701/10000000000 : ℝ)≤minorWeight p (243667/300000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (243667/300000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1587477701/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight0Corner1.range
    (RatInterval.point (243667/300000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight0Corner2 : MinorBoxPowers := ⟨⟨(6251938349200,6255665976612),(6251938349200,6255665976612)⟩,⟨(9534787062603,9535363501303),(9534787062603,9535363501303)⟩,⟨(10479850831166,10480474971506),(10479850831166,10480474971506)⟩,⟨(8277239653580,8282675547768),(8277239653580,8282675547768)⟩,⟨(50766636183449,50786403589847),(50782661435318,50802438923691)⟩⟩
private theorem minor310Cell12Weight0Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (1587477701/10000000000 : ℝ)≤minorWeight p (258467/300000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (258467/300000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1587477701/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight0Corner2.range
    (RatInterval.point (258467/300000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight0Corner3 : MinorBoxPowers := ⟨⟨(6251938349200,6255665976612),(6251938349200,6255665976612)⟩,⟨(10479850831166,10480474971506),(10479850831166,10480474971506)⟩,⟨(10479850831166,10480474971506),(10479850831166,10480474971506)⟩,⟨(8568323849516,8572922017271),(8568323849516,8572922017271)⟩,⟨(53877120648209,53898867232923),(53893695984793,53915453233882)⟩⟩
private theorem minor310Cell12Weight0Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (1587477701/10000000000 : ℝ)≤minorWeight p (258467/300000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (258467/300000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1587477701/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight0Corner3.range
    (RatInterval.point (258467/300000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight0 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(243667/300000:ℚ), (258467/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1587477701/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight0Corner0Sound p hp) (minor310Cell12Weight0Corner1Sound p hp) (minor310Cell12Weight0Corner2Sound p hp) (minor310Cell12Weight0Corner3Sound p hp)


private def minor310Cell12Weight1Corner0 : MinorBoxPowers := ⟨⟨(9534787062603,9535363501303),(9534787062603,9535363501303)⟩,⟨(9534787062603,9535363501303),(9534787062603,9535363501303)⟩,⟨(6251938349200,6255665976612),(6251938349200,6255665976612)⟩,⟨(9657774816969,9658942600454),(9657774816969,9658942600454)⟩,⟨(47731595961205,47749476245736),(47747074247219,47764964040847)⟩⟩
private theorem minor310Cell12Weight1Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (959627703/5000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (258467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (258467/300000:ℚ))
  have h0 : (((959627703/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (258467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight1Corner1 : MinorBoxPowers := ⟨⟨(9534787062603,9535363501303),(9534787062603,9535363501303)⟩,⟨(10479850831166,10480474971506),(10479850831166,10480474971506)⟩,⟨(6251938349200,6255665976612),(6251938349200,6255665976612)⟩,⟨(9997408044325,9997417043011),(9997408044325,9997417043011)⟩,⟨(50766636183449,50786403589847),(50782661435318,50802438923691)⟩⟩
private theorem minor310Cell12Weight1Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (959627703/5000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (258467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (258467/300000:ℚ))
  have h0 : (((959627703/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (258467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight1Corner2 : MinorBoxPowers := ⟨⟨(10479850831166,10480474971506),(10479850831166,10480474971506)⟩,⟨(9534787062603,9535363501303),(9534787062603,9535363501303)⟩,⟨(6251938349200,6255665976612),(6251938349200,6255665976612)⟩,⟨(9997408044325,9997417043011),(9997408044325,9997417043011)⟩,⟨(50766636183449,50786403589847),(50782661435318,50802438923691)⟩⟩
private theorem minor310Cell12Weight1Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (959627703/5000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (258467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (258467/300000:ℚ))
  have h0 : (((959627703/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (258467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight1Corner3 : MinorBoxPowers := ⟨⟨(10479850831166,10480474971506),(10479850831166,10480474971506)⟩,⟨(10479850831166,10480474971506),(10479850831166,10480474971506)⟩,⟨(6251938349200,6255665976612),(6251938349200,6255665976612)⟩,⟨(10347752509386,10348985092212),(10347752509386,10348985092212)⟩,⟨(53877120648209,53898867232923),(53893695984793,53915453233882)⟩⟩
private theorem minor310Cell12Weight1Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (959627703/5000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (258467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (258467/300000:ℚ))
  have h0 : (((959627703/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (258467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight1 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(243667/300000:ℚ), (258467/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (959627703/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(243667/300000:ℚ), (258467/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight1Corner0Sound p hp) (minor310Cell12Weight1Corner1Sound p hp) (minor310Cell12Weight1Corner2Sound p hp) (minor310Cell12Weight1Corner3Sound p hp)


private theorem minor310Cell12Weight2First (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37033/300000:ℚ), (60833/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (60833/300000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (60833/300000 : ℝ)
  have h2 : (⟨(60833/300000:ℚ), (60833/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (60833/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(13686928629/10000000000000:ℚ), (32920210557/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37033/300000:ℚ) (13686928629,13801939907)) (right:=powerIntervalFromScaled (60833/300000:ℚ) (65421526262,65840421114)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(84523929664737/10000000000000:ℚ), (84753481049019/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (84523929664737,84753481049019)) (right:=powerIntervalFromScaled (197/100:ℚ) (84523929664737,84753481049019)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(42268808296683/5000000000000:ℚ), (84819321470133/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3032786995287/312500000000:ℚ), (48855929166797/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(32710763131/5000000000000:ℚ), (32920210557/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (60833/300000:ℚ) (65421526262,65840421114)) (right:=powerIntervalFromScaled (60833/300000:ℚ) (65421526262,65840421114)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(135684245467/5000000000000:ℚ), (136684714233/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(48387907210359/5000000000000:ℚ), (4872024492133/500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (48387907210359/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell12Weight2Second (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((60833/300000 : ℝ)^p+(197/100 : ℝ)^p) (60833/300000 : ℝ) := by
  let v0 : ℝ := (60833/300000 : ℝ)
  have h0 : (⟨(60833/300000:ℚ), (60833/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (60833/300000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(32710763131/5000000000000:ℚ), (32920210557/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (60833/300000:ℚ) (65421526262,65840421114)) (right:=powerIntervalFromScaled (60833/300000:ℚ) (65421526262,65840421114)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(84523929664737/10000000000000:ℚ), (84753481049019/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (84523929664737,84753481049019)) (right:=powerIntervalFromScaled (197/100:ℚ) (84523929664737,84753481049019)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(84589351190999/10000000000000:ℚ), (84819321470133/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(48554287583633/5000000000000:ℚ), (48855929166797/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(135684245467/5000000000000:ℚ), (136684714233/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(242088014347/25000000000:ℚ), (4872024492133/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (242088014347/25000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell12Weight2Data : MinorBoxPowers := ⟨⟨(65421526262,65840421114),(65421526262,65840421114)⟩,⟨(65421526262,65840421114),(65421526262,65840421114)⟩,⟨(84523929664737,84753481049019),(84523929664737,84753481049019)⟩,⟨(253145041551,256397201857),(253145041551,256397201857)⟩,⟨(363599497823065,363912718080357),(365265785892717,365580842099206)⟩⟩

private theorem minor310Cell12Weight2 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37033/300000:ℚ), (60833/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37033/300000:ℚ), (60833/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(3525819/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(37033/300000:ℚ), (60833/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37033/300000:ℚ), (60833/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell12Weight2First p hp y hy)
  have boundY : minorWeight p (60833/300000 : ℝ) y (197/100 : ℝ)≤minorWeight p (60833/300000 : ℝ) (60833/300000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (60833/300000 : ℝ) y,minorWeight_swap p (60833/300000 : ℝ) (60833/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(60833/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell12Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell12Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (60833/300000:ℚ)) (RatInterval.point_contains (60833/300000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell12Weight2Data.range (RatInterval.point (60833/300000:ℚ)) (RatInterval.point (60833/300000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((3525819/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell12Weight3First (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37033/300000 : ℝ)^p) (60833/300000 : ℝ) := by
  let v0 : ℝ := (37033/300000 : ℝ)
  have h0 : (⟨(37033/300000:ℚ), (37033/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37033/300000:ℚ)
  let v2 : ℝ := (60833/300000 : ℝ)
  have h2 : (⟨(60833/300000:ℚ), (60833/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (60833/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(84523929664737/10000000000000:ℚ), (93159577770321/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (84523929664737,84753481049019)) (right:=powerIntervalFromScaled (203/100:ℚ) (92896109773860,93159577770321)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(13686928629/10000000000000:ℚ), (13801939907/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37033/300000:ℚ) (13686928629,13801939907)) (right:=powerIntervalFromScaled (37033/300000:ℚ) (13686928629,13801939907)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(42268808296683/5000000000000:ℚ), (23293344927557/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3032786995287/312500000000:ℚ), (107335733426183/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(32710763131/5000000000000:ℚ), (32920210557/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (60833/300000:ℚ) (65421526262,65840421114)) (right:=powerIntervalFromScaled (60833/300000:ℚ) (65421526262,65840421114)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(135684245467/5000000000000:ℚ), (136684714233/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(48387907210359/5000000000000:ℚ), (107064364935249/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (48387907210359/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell12Weight3Second (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((60833/300000 : ℝ)^p+(37033/300000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (60833/300000 : ℝ)
  have h0 : (⟨(60833/300000:ℚ), (60833/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (60833/300000:ℚ)
  let v2 : ℝ := (37033/300000 : ℝ)
  have h2 : (⟨(37033/300000:ℚ), (37033/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37033/300000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(32710763131/5000000000000:ℚ), (32920210557/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (60833/300000:ℚ) (65421526262,65840421114)) (right:=powerIntervalFromScaled (60833/300000:ℚ) (65421526262,65840421114)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(13686928629/10000000000000:ℚ), (13801939907/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37033/300000:ℚ) (13686928629,13801939907)) (right:=powerIntervalFromScaled (37033/300000:ℚ) (13686928629,13801939907)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(79108454891/10000000000000:ℚ), (79642361021/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(45408253107/5000000000000:ℚ), (91747999897/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(84523929664737/10000000000000:ℚ), (84753481049019/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (84523929664737,84753481049019)) (right:=powerIntervalFromScaled (197/100:ℚ) (84523929664737,84753481049019)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(350605260249329/10000000000000:ℚ), (351896453315527/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-351805636809313/10000000000000:ℚ), (-43814189031179/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-43814189031179/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell12Weight3Data : MinorBoxPowers := ⟨⟨(65421526262,65840421114),(65421526262,65840421114)⟩,⟨(84523929664737,84753481049019),(84523929664737,84753481049019)⟩,⟨(13686928629,13801939907),(13686928629,13801939907)⟩,⟨(3474639921264,3487416903732),(3474639921264,3487416903732)⟩,⟨(363225752651354,363538561360031),(364889147810881,365203788870273)⟩⟩

private theorem minor310Cell12Weight3 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37033/300000:ℚ), (60833/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37033/300000:ℚ), (60833/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37033/300000 : ℝ)^p) : minorWeight p x y z≤(96012381/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(37033/300000:ℚ), (60833/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37033/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell12Weight3First p hp y hy)
  have boundY : minorWeight p (60833/300000 : ℝ) y (37033/300000 : ℝ)≤minorWeight p (60833/300000 : ℝ) (197/100 : ℝ) (37033/300000 : ℝ) := by
    rw [minorWeight_swap p (60833/300000 : ℝ) y,minorWeight_swap p (60833/300000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(60833/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell12Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell12Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (60833/300000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (37033/300000:ℚ))
  have exactUpper : ((minor310Cell12Weight3Data.range (RatInterval.point (60833/300000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (37033/300000:ℚ))).hi:ℝ)≤
      (((96012381/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell12Weight4Corner0 : MinorBoxPowers := ⟨⟨(13827959039842,13833654932799),(13827959039842,13833654932799)⟩,⟨(13827959039842,13833654932799),(13827959039842,13833654932799)⟩,⟨(18593748712459,18608408355012),(18593748712459,18608408355012)⟩,⟨(12666662122908,12677099355276),(12666662122908,12677099355276)⟩,⟨(131503551105234,131584762854394),(131628191011478,131709509632662)⟩⟩
private theorem minor310Cell12Weight4Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (870444249/10000000000 : ℝ)≤minorWeight p (332533/300000 : ℝ) (332533/300000 : ℝ) (365333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (332533/300000:ℚ))
    (RatInterval.point_contains (332533/300000:ℚ)) (RatInterval.point_contains (365333/300000:ℚ))
  have h0 : (((870444249/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight4Corner0.range
    (RatInterval.point (332533/300000:ℚ)) (RatInterval.point (332533/300000:ℚ))
    (RatInterval.point (365333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight4Corner1 : MinorBoxPowers := ⟨⟨(13827959039842,13833654932799),(13827959039842,13833654932799)⟩,⟨(18593748712459,18608408355012),(18593748712459,18608408355012)⟩,⟨(18593748712459,18608408355012),(18593748712459,18608408355012)⟩,⟨(14111161212727,14128103833334),(14111161212727,14128103833334)⟩,⟨(155093496324499,155195412067228),(155272624160519,155374700588434)⟩⟩
private theorem minor310Cell12Weight4Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (870444249/10000000000 : ℝ)≤minorWeight p (332533/300000 : ℝ) (365333/300000 : ℝ) (365333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (332533/300000:ℚ))
    (RatInterval.point_contains (365333/300000:ℚ)) (RatInterval.point_contains (365333/300000:ℚ))
  have h0 : (((870444249/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight4Corner1.range
    (RatInterval.point (332533/300000:ℚ)) (RatInterval.point (365333/300000:ℚ))
    (RatInterval.point (365333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight4Corner2 : MinorBoxPowers := ⟨⟨(18593748712459,18608408355012),(18593748712459,18608408355012)⟩,⟨(13827959039842,13833654932799),(13827959039842,13833654932799)⟩,⟨(18593748712459,18608408355012),(18593748712459,18608408355012)⟩,⟨(14111161212727,14128103833334),(14111161212727,14128103833334)⟩,⟨(155093496324499,155195412067228),(155272624160519,155374700588434)⟩⟩
private theorem minor310Cell12Weight4Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (870444249/10000000000 : ℝ)≤minorWeight p (365333/300000 : ℝ) (332533/300000 : ℝ) (365333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (365333/300000:ℚ))
    (RatInterval.point_contains (332533/300000:ℚ)) (RatInterval.point_contains (365333/300000:ℚ))
  have h0 : (((870444249/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight4Corner2.range
    (RatInterval.point (365333/300000:ℚ)) (RatInterval.point (332533/300000:ℚ))
    (RatInterval.point (365333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight4Corner3 : MinorBoxPowers := ⟨⟨(18593748712459,18608408355012),(18593748712459,18608408355012)⟩,⟨(18593748712459,18608408355012),(18593748712459,18608408355012)⟩,⟨(18593748712459,18608408355012),(18593748712459,18608408355012)⟩,⟨(15720390173781,15745188416654),(15720390173781,15745188416654)⟩,⟨(180237634946816,180362566935764),(180476763782402,180601918902025)⟩⟩
private theorem minor310Cell12Weight4Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (870444249/10000000000 : ℝ)≤minorWeight p (365333/300000 : ℝ) (365333/300000 : ℝ) (365333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (365333/300000:ℚ))
    (RatInterval.point_contains (365333/300000:ℚ)) (RatInterval.point_contains (365333/300000:ℚ))
  have h0 : (((870444249/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight4Corner3.range
    (RatInterval.point (365333/300000:ℚ)) (RatInterval.point (365333/300000:ℚ))
    (RatInterval.point (365333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight4 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(332533/300000:ℚ), (365333/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(332533/300000:ℚ), (365333/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(332533/300000:ℚ), (365333/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (870444249/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(332533/300000:ℚ), (365333/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight4Corner0Sound p hp) (minor310Cell12Weight4Corner1Sound p hp) (minor310Cell12Weight4Corner2Sound p hp) (minor310Cell12Weight4Corner3Sound p hp)


private def minor310Cell12Weight5Corner0 : MinorBoxPowers := ⟨⟨(4863124280734,4867575359327),(4863124280734,4867575359327)⟩,⟨(9084572734811,9085679637787),(9084572734811,9085679637787)⟩,⟨(10975178273740,10976476002957),(10975178273740,10976476002957)⟩,⟨(7418808612230,7426503602148),(7418808612230,7426503602148)⟩,⟨(46474221754926,46491333625745),(46495730767676,46512855715256)⟩⟩
private theorem minor310Cell12Weight5Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (30226791/200000000 : ℝ)≤minorWeight p (238667/300000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (238667/300000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((30226791/200000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight5Corner0.range
    (RatInterval.point (238667/300000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight5Corner1 : MinorBoxPowers := ⟨⟨(4863124280734,4867575359327),(4863124280734,4867575359327)⟩,⟨(10975178273740,10976476002957),(10975178273740,10976476002957)⟩,⟨(10975178273740,10976476002957),(10975178273740,10976476002957)⟩,⟨(7949899023210,7956234575784),(7949899023210,7956234575784)⟩,⟨(52557519010590,52578420534827),(52580757590566,52601673928431)⟩⟩
private theorem minor310Cell12Weight5Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (30226791/200000000 : ℝ)≤minorWeight p (238667/300000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (238667/300000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((30226791/200000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight5Corner1.range
    (RatInterval.point (238667/300000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight5Corner2 : MinorBoxPowers := ⟨⟨(6641143592242,6644594013856),(6641143592242,6644594013856)⟩,⟨(9084572734811,9085679637787),(9084572734811,9085679637787)⟩,⟨(10975178273740,10976476002957),(10975178273740,10976476002957)⟩,⟨(8313692653496,8319025553826),(8313692653496,8319025553826)⟩,⟨(52186789362242,52207454895661),(52206042938018,52226720711942)⟩⟩
private theorem minor310Cell12Weight5Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (30226791/200000000 : ℝ)≤minorWeight p (263467/300000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (263467/300000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((30226791/200000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight5Corner2.range
    (RatInterval.point (263467/300000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight5Corner3 : MinorBoxPowers := ⟨⟨(6641143592242,6644594013856),(6641143592242,6644594013856)⟩,⟨(10975178273740,10976476002957),(10975178273740,10976476002957)⟩,⟨(10975178273740,10976476002957),(10975178273740,10976476002957)⟩,⟨(8908845147500,8912419934603),(8908845147500,8912419934603)⟩,⟨(58552405515537,58577207241296),(58573236601346,58598052145350)⟩⟩
private theorem minor310Cell12Weight5Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (30226791/200000000 : ℝ)≤minorWeight p (263467/300000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (263467/300000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((30226791/200000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight5Corner3.range
    (RatInterval.point (263467/300000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight5 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(238667/300000:ℚ), (263467/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (30226791/200000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight5Corner0Sound p hp) (minor310Cell12Weight5Corner1Sound p hp) (minor310Cell12Weight5Corner2Sound p hp) (minor310Cell12Weight5Corner3Sound p hp)


private def minor310Cell12Weight6Corner0 : MinorBoxPowers := ⟨⟨(9084572734811,9085679637787),(9084572734811,9085679637787)⟩,⟨(9084572734811,9085679637787),(9084572734811,9085679637787)⟩,⟨(6641143592242,6644594013856),(6641143592242,6644594013856)⟩,⟨(9322278554830,9324550425353),(9322278554830,9324550425353)⟩,⟨(46121573017996,46138470831352),(46139288788982,46156197340412)⟩⟩
private theorem minor310Cell12Weight6Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (182637977/1000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (263467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (263467/300000:ℚ))
  have h0 : (((182637977/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (263467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight6Corner1 : MinorBoxPowers := ⟨⟨(9084572734811,9085679637787),(9084572734811,9085679637787)⟩,⟨(10975178273740,10976476002957),(10975178273740,10976476002957)⟩,⟨(6641143592242,6644594013856),(6641143592242,6644594013856)⟩,⟨(9989632709350,9989668688289),(9989632709350,9989668688289)⟩,⟨(52186789362242,52207454895661),(52206042938018,52226720711942)⟩⟩
private theorem minor310Cell12Weight6Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (182637977/1000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (263467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (263467/300000:ℚ))
  have h0 : (((182637977/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (263467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight6Corner2 : MinorBoxPowers := ⟨⟨(10975178273740,10976476002957),(10975178273740,10976476002957)⟩,⟨(9084572734811,9085679637787),(9084572734811,9085679637787)⟩,⟨(6641143592242,6644594013856),(6641143592242,6644594013856)⟩,⟨(9989632709350,9989668688289),(9989632709350,9989668688289)⟩,⟨(52186789362242,52207454895661),(52206042938018,52226720711942)⟩⟩
private theorem minor310Cell12Weight6Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (182637977/1000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (263467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (263467/300000:ℚ))
  have h0 : (((182637977/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (263467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight6Corner3 : MinorBoxPowers := ⟨⟨(10975178273740,10976476002957),(10975178273740,10976476002957)⟩,⟨(10975178273740,10976476002957),(10975178273740,10976476002957)⟩,⟨(6641143592242,6644594013856),(6641143592242,6644594013856)⟩,⟨(10702229700041,10704760760022),(10702229700041,10704760760022)⟩,⟨(58552405515537,58577207241296),(58573236601346,58598052145350)⟩⟩
private theorem minor310Cell12Weight6Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (182637977/1000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (263467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (263467/300000:ℚ))
  have h0 : (((182637977/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (263467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight6 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(238667/300000:ℚ), (263467/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (182637977/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(238667/300000:ℚ), (263467/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight6Corner0Sound p hp) (minor310Cell12Weight6Corner1Sound p hp) (minor310Cell12Weight6Corner2Sound p hp) (minor310Cell12Weight6Corner3Sound p hp)


private theorem minor310Cell12Weight7First (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(27533/300000:ℚ), (70333/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (70333/300000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (70333/300000 : ℝ)
  have h2 : (⟨(70333/300000:ℚ), (70333/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (70333/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1344225579/2500000000000:ℚ), (3248847243/312500000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27533/300000:ℚ) (5376902316,5428517194)) (right:=powerIntervalFromScaled (70333/300000:ℚ) (103361647181,103963111776)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(20134453882007/2500000000000:ℚ), (80751584494019/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (80537815528028,80751584494019)) (right:=powerIntervalFromScaled (97/50:ℚ) (80537815528028,80751584494019)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10067899053793/1250000000000:ℚ), (16171109521159/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(46231792455017/5000000000000:ℚ), (23286397710469/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(103361647181/10000000000000:ℚ), (3248847243/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (70333/300000:ℚ) (103361647181,103963111776)) (right:=powerIntervalFromScaled (70333/300000:ℚ) (103361647181,103963111776)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(214372056253/5000000000000:ℚ), (215827420047/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(4601596503497/500000000000:ℚ), (9271684672937/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (4601596503497/500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell12Weight7Second (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((70333/300000 : ℝ)^p+(97/50 : ℝ)^p) (70333/300000 : ℝ) := by
  let v0 : ℝ := (70333/300000 : ℝ)
  have h0 : (⟨(70333/300000:ℚ), (70333/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (70333/300000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(103361647181/10000000000000:ℚ), (3248847243/312500000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (70333/300000:ℚ) (103361647181,103963111776)) (right:=powerIntervalFromScaled (70333/300000:ℚ) (103361647181,103963111776)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(20134453882007/2500000000000:ℚ), (80751584494019/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (80537815528028,80751584494019)) (right:=powerIntervalFromScaled (97/50:ℚ) (80537815528028,80751584494019)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(80641177175209/10000000000000:ℚ), (16171109521159/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(92576071397139/10000000000000:ℚ), (23286397710469/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(214372056253/5000000000000:ℚ), (215827420047/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(18428883311409/2000000000000:ℚ), (9271684672937/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (18428883311409/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell12Weight7Data : MinorBoxPowers := ⟨⟨(103361647181,103963111776),(103361647181,103963111776)⟩,⟨(103361647181,103963111776),(103361647181,103963111776)⟩,⟨(80537815528028,80751584494019),(80537815528028,80751584494019)⟩,⟨(353644813358,357772528180),(353644813358,357772528180)⟩,⟨(335792451966547,336075310963220),(337297834583686,337582323492507)⟩⟩

private theorem minor310Cell12Weight7 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(27533/300000:ℚ), (70333/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(27533/300000:ℚ), (70333/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(5327287/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(27533/300000:ℚ), (70333/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(27533/300000:ℚ), (70333/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell12Weight7First p hp y hy)
  have boundY : minorWeight p (70333/300000 : ℝ) y (97/50 : ℝ)≤minorWeight p (70333/300000 : ℝ) (70333/300000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (70333/300000 : ℝ) y,minorWeight_swap p (70333/300000 : ℝ) (70333/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(70333/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell12Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell12Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (70333/300000:ℚ)) (RatInterval.point_contains (70333/300000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell12Weight7Data.range (RatInterval.point (70333/300000:ℚ)) (RatInterval.point (70333/300000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((5327287/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell12Weight8First (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(27533/300000 : ℝ)^p) (70333/300000 : ℝ) := by
  let v0 : ℝ := (27533/300000 : ℝ)
  have h0 : (⟨(27533/300000:ℚ), (27533/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27533/300000:ℚ)
  let v2 : ℝ := (70333/300000 : ℝ)
  have h2 : (⟨(70333/300000:ℚ), (70333/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (70333/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(20134453882007/2500000000000:ℚ), (48784233187029/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (80537815528028,80751584494019)) (right:=powerIntervalFromScaled (103/50:ℚ) (97286820407120,97568466374058)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1344225579/2500000000000:ℚ), (2714258597/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27533/300000:ℚ) (5376902316,5428517194)) (right:=powerIntervalFromScaled (27533/300000:ℚ) (5376902316,5428517194)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10067899053793/1250000000000:ℚ), (24393473722813/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(46231792455017/5000000000000:ℚ), (112405126914723/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(103361647181/10000000000000:ℚ), (3248847243/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (70333/300000:ℚ) (103361647181,103963111776)) (right:=powerIntervalFromScaled (70333/300000:ℚ) (103361647181,103963111776)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(214372056253/5000000000000:ℚ), (215827420047/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(4601596503497/500000000000:ℚ), (111976382802217/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (4601596503497/500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell12Weight8Second (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((70333/300000 : ℝ)^p+(27533/300000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (70333/300000 : ℝ)
  have h0 : (⟨(70333/300000:ℚ), (70333/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (70333/300000:ℚ)
  let v2 : ℝ := (27533/300000 : ℝ)
  have h2 : (⟨(27533/300000:ℚ), (27533/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27533/300000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(103361647181/10000000000000:ℚ), (3248847243/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (70333/300000:ℚ) (103361647181,103963111776)) (right:=powerIntervalFromScaled (70333/300000:ℚ) (103361647181,103963111776)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(1344225579/2500000000000:ℚ), (2714258597/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27533/300000:ℚ) (5376902316,5428517194)) (right:=powerIntervalFromScaled (27533/300000:ℚ) (5376902316,5428517194)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(108738549497/10000000000000:ℚ), (10939162897/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(62415927411/5000000000000:ℚ), (63009578287/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(20134453882007/2500000000000:ℚ), (80751584494019/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (80537815528028,80751584494019)) (right:=powerIntervalFromScaled (97/50:ℚ) (80537815528028,80751584494019)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(16703542940513/500000000000:ℚ), (335280578819167/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-67031149392869/2000000000000:ℚ), (-166972419826843/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-166972419826843/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell12Weight8Data : MinorBoxPowers := ⟨⟨(103361647181,103963111776),(103361647181,103963111776)⟩,⟨(80537815528028,80751584494019),(80537815528028,80751584494019)⟩,⟨(5376902316,5428517194),(5376902316,5428517194)⟩,⟨(4034885726144,4047621376947),(4034885726144,4047621376947)⟩,⟨(335107201048664,335389318644265),(336607487854530,336891229108666)⟩⟩

private theorem minor310Cell12Weight8 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(27533/300000:ℚ), (70333/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(27533/300000:ℚ), (70333/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(27533/300000 : ℝ)^p) : minorWeight p x y z≤(120785867/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(27533/300000:ℚ), (70333/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(27533/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell12Weight8First p hp y hy)
  have boundY : minorWeight p (70333/300000 : ℝ) y (27533/300000 : ℝ)≤minorWeight p (70333/300000 : ℝ) (97/50 : ℝ) (27533/300000 : ℝ) := by
    rw [minorWeight_swap p (70333/300000 : ℝ) y,minorWeight_swap p (70333/300000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(70333/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell12Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell12Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (70333/300000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (27533/300000:ℚ))
  have exactUpper : ((minor310Cell12Weight8Data.range (RatInterval.point (70333/300000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (27533/300000:ℚ))).hi:ℝ)≤
      (((120785867/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell12Weight9Corner0 : MinorBoxPowers := ⟨⟨(12076815782838,12079711841559),(12076815782838,12079711841559)⟩,⟨(12076815782838,12079711841559),(12076815782838,12079711841559)⟩,⟨(20930481528774,20950134590484),(20930481528774,20950134590484)⟩,⟨(11475514730145,11481019119693),(11475514730145,11481019119693)⟩,⟨(125976237530576,126052738790489),(126095875072219,126172477682866)⟩⟩
private theorem minor310Cell12Weight9Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (777347379/10000000000 : ℝ)≤minorWeight p (318533/300000 : ℝ) (318533/300000 : ℝ) (379333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (318533/300000:ℚ))
    (RatInterval.point_contains (318533/300000:ℚ)) (RatInterval.point_contains (379333/300000:ℚ))
  have h0 : (((777347379/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight9Corner0.range
    (RatInterval.point (318533/300000:ℚ)) (RatInterval.point (318533/300000:ℚ))
    (RatInterval.point (379333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight9Corner1 : MinorBoxPowers := ⟨⟨(12076815782838,12079711841559),(12076815782838,12079711841559)⟩,⟨(20930481528774,20950134590484),(20930481528774,20950134590484)⟩,⟨(20930481528774,20950134590484),(20930481528774,20950134590484)⟩,⟨(14023827635621,14040361683307),(14023827635621,14040361683307)⟩,⟨(170330137970621,170445893409015),(170554403489394,170670365148177)⟩⟩
private theorem minor310Cell12Weight9Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (777347379/10000000000 : ℝ)≤minorWeight p (318533/300000 : ℝ) (379333/300000 : ℝ) (379333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (318533/300000:ℚ))
    (RatInterval.point_contains (379333/300000:ℚ)) (RatInterval.point_contains (379333/300000:ℚ))
  have h0 : (((777347379/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight9Corner1.range
    (RatInterval.point (318533/300000:ℚ)) (RatInterval.point (379333/300000:ℚ))
    (RatInterval.point (379333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight9Corner2 : MinorBoxPowers := ⟨⟨(20930481528774,20950134590484),(20930481528774,20950134590484)⟩,⟨(12076815782838,12079711841559),(12076815782838,12079711841559)⟩,⟨(20930481528774,20950134590484),(20930481528774,20950134590484)⟩,⟨(14023827635621,14040361683307),(14023827635621,14040361683307)⟩,⟨(170330137970621,170445893409015),(170554403489394,170670365148177)⟩⟩
private theorem minor310Cell12Weight9Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (777347379/10000000000 : ℝ)≤minorWeight p (379333/300000 : ℝ) (318533/300000 : ℝ) (379333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (379333/300000:ℚ))
    (RatInterval.point_contains (318533/300000:ℚ)) (RatInterval.point_contains (379333/300000:ℚ))
  have h0 : (((777347379/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight9Corner2.range
    (RatInterval.point (379333/300000:ℚ)) (RatInterval.point (318533/300000:ℚ))
    (RatInterval.point (379333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight9Corner3 : MinorBoxPowers := ⟨⟨(20930481528774,20950134590484),(20930481528774,20950134590484)⟩,⟨(20930481528774,20950134590484),(20930481528774,20950134590484)⟩,⟨(20930481528774,20950134590484),(20930481528774,20950134590484)⟩,⟨(17138032252007,17170231504967),(17138032252007,17170231504967)⟩,⟨(219957250628114,220120218723500),(220304820098423,220468129123485)⟩⟩
private theorem minor310Cell12Weight9Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (777347379/10000000000 : ℝ)≤minorWeight p (379333/300000 : ℝ) (379333/300000 : ℝ) (379333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (379333/300000:ℚ))
    (RatInterval.point_contains (379333/300000:ℚ)) (RatInterval.point_contains (379333/300000:ℚ))
  have h0 : (((777347379/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight9Corner3.range
    (RatInterval.point (379333/300000:ℚ)) (RatInterval.point (379333/300000:ℚ))
    (RatInterval.point (379333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight9 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(318533/300000:ℚ), (379333/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(318533/300000:ℚ), (379333/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(318533/300000:ℚ), (379333/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (777347379/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(318533/300000:ℚ), (379333/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight9Corner0Sound p hp) (minor310Cell12Weight9Corner1Sound p hp) (minor310Cell12Weight9Corner2Sound p hp) (minor310Cell12Weight9Corner3Sound p hp)


private def minor310Cell12Weight10Corner0 : MinorBoxPowers := ⟨⟨(4549176171493,4553725536492),(4549176171493,4553725536492)⟩,⟨(8649094201209,8650687301359),(8649094201209,8650687301359)⟩,⟨(11486245180979,11488267713980),(11486245180979,11488267713980)⟩,⟨(7111224404077,7119647069276),(7111224404077,7119647069276)⟩,⟨(45728907707239,45745567934042),(45754357518650,45771033119720)⟩⟩
private theorem minor310Cell12Weight10Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (717605151/5000000000 : ℝ)≤minorWeight p (77889/100000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (77889/100000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((717605151/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight10Corner0.range
    (RatInterval.point (77889/100000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight10Corner1 : MinorBoxPowers := ⟨⟨(4549176171493,4553725536492),(4549176171493,4553725536492)⟩,⟨(11486245180979,11488267713980),(11486245180979,11488267713980)⟩,⟨(11486245180979,11488267713980),(11486245180979,11488267713980)⟩,⟨(7888645971403,7895144743708),(7888645971403,7895144743708)⟩,⟨(54913800284206,54936216194312),(54942652782178,54965087388242)⟩⟩
private theorem minor310Cell12Weight10Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (717605151/5000000000 : ℝ)≤minorWeight p (77889/100000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (77889/100000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((717605151/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight10Corner1.range
    (RatInterval.point (77889/100000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight10Corner2 : MinorBoxPowers := ⟨⟨(7046572956587,7049703865734),(7046572956587,7049703865734)⟩,⟨(8649094201209,8650687301359),(8649094201209,8650687301359)⟩,⟨(11486245180979,11488267713980),(11486245180979,11488267713980)⟩,⟨(8344542418626,8349787723959),(8344542418626,8349787723959)⟩,⟨(53778137352790,53799820278293),(53800594625943,53822291990583)⟩⟩
private theorem minor310Cell12Weight10Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (717605151/5000000000 : ℝ)≤minorWeight p (89489/100000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (89489/100000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((717605151/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight10Corner2.range
    (RatInterval.point (89489/100000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight10Corner3 : MinorBoxPowers := ⟨⟨(7046572956587,7049703865734),(7046572956587,7049703865734)⟩,⟨(11486245180979,11488267713980),(11486245180979,11488267713980)⟩,⟨(11486245180979,11488267713980),(11486245180979,11488267713980)⟩,⟨(9256794216219,9259276761677),(9256794216219,9259276761677)⟩,⟨(63554066025188,63582235200147),(63579626905072,63607813538306)⟩⟩
private theorem minor310Cell12Weight10Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (717605151/5000000000 : ℝ)≤minorWeight p (89489/100000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (89489/100000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((717605151/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight10Corner3.range
    (RatInterval.point (89489/100000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight10 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(77889/100000:ℚ), (89489/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (717605151/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight10Corner0Sound p hp) (minor310Cell12Weight10Corner1Sound p hp) (minor310Cell12Weight10Corner2Sound p hp) (minor310Cell12Weight10Corner3Sound p hp)


private def minor310Cell12Weight11Corner0 : MinorBoxPowers := ⟨⟨(8649094201209,8650687301359),(8649094201209,8650687301359)⟩,⟨(8649094201209,8650687301359),(8649094201209,8650687301359)⟩,⟨(7046572956587,7049703865734),(7046572956587,7049703865734)⟩,⟨(8993479895060,8996793267150),(8993479895060,8996793267150)⟩,⟨(44675013213427,44691039785765),(44694517463950,44710555709516)⟩⟩
private theorem minor310Cell12Weight11Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (1739324183/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (89489/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (89489/100000:ℚ))
  have h0 : (((1739324183/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (89489/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight11Corner1 : MinorBoxPowers := ⟨⟨(8649094201209,8650687301359),(8649094201209,8650687301359)⟩,⟨(11486245180979,11488267713980),(11486245180979,11488267713980)⟩,⟨(7046572956587,7049703865734),(7046572956587,7049703865734)⟩,⟨(9976675592235,9976756485570),(9976675592235,9976756485570)⟩,⟨(53778137352790,53799820278293),(53800594625943,53822291990583)⟩⟩
private theorem minor310Cell12Weight11Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (1739324183/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (89489/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (89489/100000:ℚ))
  have h0 : (((1739324183/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (89489/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight11Corner2 : MinorBoxPowers := ⟨⟨(11486245180979,11488267713980),(11486245180979,11488267713980)⟩,⟨(8649094201209,8650687301359),(8649094201209,8650687301359)⟩,⟨(7046572956587,7049703865734),(7046572956587,7049703865734)⟩,⟨(9976675592235,9976756485570),(9976675592235,9976756485570)⟩,⟨(53778137352790,53799820278293),(53800594625943,53822291990583)⟩⟩
private theorem minor310Cell12Weight11Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (1739324183/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (89489/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (89489/100000:ℚ))
  have h0 : (((1739324183/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (89489/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight11Corner3 : MinorBoxPowers := ⟨⟨(11486245180979,11488267713980),(11486245180979,11488267713980)⟩,⟨(11486245180979,11488267713980),(11486245180979,11488267713980)⟩,⟨(7046572956587,7049703865734),(7046572956587,7049703865734)⟩,⟨(11063460837293,11067357356010),(11063460837293,11067357356010)⟩,⟨(63554066025188,63582235200147),(63579626905072,63607813538306)⟩⟩
private theorem minor310Cell12Weight11Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (1739324183/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (89489/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (89489/100000:ℚ))
  have h0 : (((1739324183/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (89489/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight11 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(77889/100000:ℚ), (89489/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1739324183/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(77889/100000:ℚ), (89489/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight11Corner0Sound p hp) (minor310Cell12Weight11Corner1Sound p hp) (minor310Cell12Weight11Corner2Sound p hp) (minor310Cell12Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell12Weight12First (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(6011/100000:ℚ), (26611/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (26611/100000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (26611/100000 : ℝ)
  have h2 : (⟨(26611/100000:ℚ), (26611/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (26611/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(708288337/5000000000000:ℚ), (154914704083/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6011/100000:ℚ) (1416576674,1432597867)) (right:=powerIntervalFromScaled (26611/100000:ℚ) (154096539689,154914704083)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(19170482722337/2500000000000:ℚ), (76880672495407/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (76681930889348,76880672495407)) (right:=powerIntervalFromScaled (191/100:ℚ) (76681930889348,76880672495407)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(38341673733011/5000000000000:ℚ), (7703558719949/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(88032482890993/10000000000000:ℚ), (88744996453813/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(154096539689/10000000000000:ℚ), (154914704083/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26611/100000:ℚ) (154096539689,154914704083)) (right:=powerIntervalFromScaled (26611/100000:ℚ) (154096539689,154914704083)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(639192446629/10000000000000:ℚ), (643205851353/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(2184731925991/250000000000:ℚ), (5506612750449/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (2184731925991/250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell12Weight12Second (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((26611/100000 : ℝ)^p+(191/100 : ℝ)^p) (26611/100000 : ℝ) := by
  let v0 : ℝ := (26611/100000 : ℝ)
  have h0 : (⟨(26611/100000:ℚ), (26611/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (26611/100000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(154096539689/10000000000000:ℚ), (154914704083/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26611/100000:ℚ) (154096539689,154914704083)) (right:=powerIntervalFromScaled (26611/100000:ℚ) (154096539689,154914704083)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(19170482722337/2500000000000:ℚ), (76880672495407/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (76681930889348,76880672495407)) (right:=powerIntervalFromScaled (191/100:ℚ) (76681930889348,76880672495407)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(76836027429037/10000000000000:ℚ), (7703558719949/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(44103879744267/5000000000000:ℚ), (88744996453813/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(639192446629/10000000000000:ℚ), (643205851353/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(87564553637181/10000000000000:ℚ), (5506612750449/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (87564553637181/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell12Weight12Data : MinorBoxPowers := ⟨⟨(154096539689,154914704083),(154096539689,154914704083)⟩,⟨(154096539689,154914704083),(154096539689,154914704083)⟩,⟨(76681930889348,76880672495407),(76681930889348,76880672495407)⟩,⟨(473522907069,478564526690),(473522907069,478564526690)⟩,⟨(309944054639808,310199185883640),(311302358050576,311558933844892)⟩⟩

private theorem minor310Cell12Weight12 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(6011/100000:ℚ), (26611/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(6011/100000:ℚ), (26611/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(482511/312500000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(6011/100000:ℚ), (26611/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(6011/100000:ℚ), (26611/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell12Weight12First p hp y hy)
  have boundY : minorWeight p (26611/100000 : ℝ) y (191/100 : ℝ)≤minorWeight p (26611/100000 : ℝ) (26611/100000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (26611/100000 : ℝ) y,minorWeight_swap p (26611/100000 : ℝ) (26611/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(26611/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell12Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell12Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (26611/100000:ℚ)) (RatInterval.point_contains (26611/100000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell12Weight12Data.range (RatInterval.point (26611/100000:ℚ)) (RatInterval.point (26611/100000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((482511/312500000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell12Weight13First (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(6011/100000 : ℝ)^p) (26611/100000 : ℝ) := by
  let v0 : ℝ := (6011/100000 : ℝ)
  have h0 : (⟨(6011/100000:ℚ), (6011/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6011/100000:ℚ)
  let v2 : ℝ := (26611/100000 : ℝ)
  have h2 : (⟨(26611/100000:ℚ), (26611/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (26611/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(19170482722337/2500000000000:ℚ), (797794658383/78125000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (76681930889348,76880672495407)) (right:=powerIntervalFromScaled (209/100:ℚ) (101817049728269,102117716273024)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(708288337/5000000000000:ℚ), (1432597867/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6011/100000:ℚ) (1416576674,1432597867)) (right:=powerIntervalFromScaled (6011/100000:ℚ) (1416576674,1432597867)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(38341673733011/5000000000000:ℚ), (102119148870891/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(88032482890993/10000000000000:ℚ), (117641259499267/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(154096539689/10000000000000:ℚ), (154914704083/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26611/100000:ℚ) (154096539689,154914704083)) (right:=powerIntervalFromScaled (26611/100000:ℚ) (154096539689,154914704083)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(639192446629/10000000000000:ℚ), (643205851353/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(2184731925991/250000000000:ℚ), (58501033526319/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (2184731925991/250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell12Weight13Second (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((26611/100000 : ℝ)^p+(6011/100000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (26611/100000 : ℝ)
  have h0 : (⟨(26611/100000:ℚ), (26611/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (26611/100000:ℚ)
  let v2 : ℝ := (6011/100000 : ℝ)
  have h2 : (⟨(6011/100000:ℚ), (6011/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6011/100000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(154096539689/10000000000000:ℚ), (154914704083/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26611/100000:ℚ) (154096539689,154914704083)) (right:=powerIntervalFromScaled (26611/100000:ℚ) (154096539689,154914704083)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(708288337/5000000000000:ℚ), (1432597867/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6011/100000:ℚ) (1416576674,1432597867)) (right:=powerIntervalFromScaled (6011/100000:ℚ) (1416576674,1432597867)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(155513116363/10000000000000:ℚ), (3126946039/200000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(11158066099/625000000000:ℚ), (180112091847/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(19170482722337/2500000000000:ℚ), (76880672495407/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (76681930889348,76880672495407)) (right:=powerIntervalFromScaled (191/100:ℚ) (76681930889348,76880672495407)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(63615329865803/2000000000000:ℚ), (31920855220093/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-159515011571673/5000000000000:ℚ), (-19868533577323/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-19868533577323/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell12Weight13Data : MinorBoxPowers := ⟨⟨(154096539689,154914704083),(154096539689,154914704083)⟩,⟨(76681930889348,76880672495407),(76681930889348,76880672495407)⟩,⟨(1416576674,1432597867),(1416576674,1432597867)⟩,⟨(4585861515169,4598292117717),(4585861515169,4598292117717)⟩,⟨(308910699519979,309164732750623),(310261731801639,310517200766223)⟩⟩

private theorem minor310Cell12Weight13 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(6011/100000:ℚ), (26611/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(6011/100000:ℚ), (26611/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(6011/100000 : ℝ)^p) : minorWeight p x y z≤(74427531/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(6011/100000:ℚ), (26611/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(6011/100000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell12Weight13First p hp y hy)
  have boundY : minorWeight p (26611/100000 : ℝ) y (6011/100000 : ℝ)≤minorWeight p (26611/100000 : ℝ) (191/100 : ℝ) (6011/100000 : ℝ) := by
    rw [minorWeight_swap p (26611/100000 : ℝ) y,minorWeight_swap p (26611/100000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(26611/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell12Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell12Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (26611/100000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (6011/100000:ℚ))
  have exactUpper : ((minor310Cell12Weight13Data.range (RatInterval.point (26611/100000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (6011/100000:ℚ))).hi:ℝ)≤
      (((74427531/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell12Weight14Corner0 : MinorBoxPowers := ⟨⟨(10483426580085,10484055477948),(10483426580085,10484055477948)⟩,⟨(10483426580085,10484055477948),(10483426580085,10484055477948)⟩,⟨(23459998535842,23485431136006),(23459998535842,23485431136006)⟩,⟨(10350327496487,10351569360305),(10350327496487,10351569360305)⟩,⟨(122901927572469,122975833856564),(123026170142033,123100180942749)⟩⟩
private theorem minor310Cell12Weight14Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (13941193/200000000 : ℝ)≤minorWeight p (101511/100000 : ℝ) (101511/100000 : ℝ) (131111/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (101511/100000:ℚ))
    (RatInterval.point_contains (101511/100000:ℚ)) (RatInterval.point_contains (131111/100000:ℚ))
  have h0 : (((13941193/200000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight14Corner0.range
    (RatInterval.point (101511/100000:ℚ)) (RatInterval.point (101511/100000:ℚ))
    (RatInterval.point (131111/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight14Corner1 : MinorBoxPowers := ⟨⟨(10483426580085,10484055477948),(10483426580085,10484055477948)⟩,⟨(23459998535842,23485431136006),(23459998535842,23485431136006)⟩,⟨(23459998535842,23485431136006),(23459998535842,23485431136006)⟩,⟨(13884388808188,13900274470285),(13884388808188,13900274470285)⟩,⟨(189142831820589,189276123732670),(189428364409494,189561926060490)⟩⟩
private theorem minor310Cell12Weight14Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (13941193/200000000 : ℝ)≤minorWeight p (101511/100000 : ℝ) (131111/100000 : ℝ) (131111/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (101511/100000:ℚ))
    (RatInterval.point_contains (131111/100000:ℚ)) (RatInterval.point_contains (131111/100000:ℚ))
  have h0 : (((13941193/200000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight14Corner1.range
    (RatInterval.point (101511/100000:ℚ)) (RatInterval.point (131111/100000:ℚ))
    (RatInterval.point (131111/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight14Corner2 : MinorBoxPowers := ⟨⟨(23459998535842,23485431136006),(23459998535842,23485431136006)⟩,⟨(10483426580085,10484055477948),(10483426580085,10484055477948)⟩,⟨(23459998535842,23485431136006),(23459998535842,23485431136006)⟩,⟨(13884388808188,13900274470285),(13884388808188,13900274470285)⟩,⟨(189142831820589,189276123732670),(189428364409494,189561926060490)⟩⟩
private theorem minor310Cell12Weight14Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (13941193/200000000 : ℝ)≤minorWeight p (131111/100000 : ℝ) (101511/100000 : ℝ) (131111/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (131111/100000:ℚ))
    (RatInterval.point_contains (101511/100000:ℚ)) (RatInterval.point_contains (131111/100000:ℚ))
  have h0 : (((13941193/200000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight14Corner2.range
    (RatInterval.point (131111/100000:ℚ)) (RatInterval.point (101511/100000:ℚ))
    (RatInterval.point (131111/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight14Corner3 : MinorBoxPowers := ⟨⟨(23459998535842,23485431136006),(23459998535842,23485431136006)⟩,⟨(23459998535842,23485431136006),(23459998535842,23485431136006)⟩,⟨(23459998535842,23485431136006),(23459998535842,23485431136006)⟩,⟨(18625135546905,18665539844633),(18625135546905,18665539844633)⟩,⟨(266499283241028,266709001049120),(266985503062093,267195720200677)⟩⟩
private theorem minor310Cell12Weight14Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (13941193/200000000 : ℝ)≤minorWeight p (131111/100000 : ℝ) (131111/100000 : ℝ) (131111/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (131111/100000:ℚ))
    (RatInterval.point_contains (131111/100000:ℚ)) (RatInterval.point_contains (131111/100000:ℚ))
  have h0 : (((13941193/200000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight14Corner3.range
    (RatInterval.point (131111/100000:ℚ)) (RatInterval.point (131111/100000:ℚ))
    (RatInterval.point (131111/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight14 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(101511/100000:ℚ), (131111/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(101511/100000:ℚ), (131111/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(101511/100000:ℚ), (131111/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (13941193/200000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(101511/100000:ℚ), (131111/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight14Corner0Sound p hp) (minor310Cell12Weight14Corner1Sound p hp) (minor310Cell12Weight14Corner2Sound p hp) (minor310Cell12Weight14Corner3Sound p hp)


private def minor310Cell12Weight15Corner0 : MinorBoxPowers := ⟨⟨(4249356995596,4253974570814),(4249356995596,4253974570814)⟩,⟨(8228089263454,8230125980872),(8228089263454,8230125980872)⟩,⟨(12013314973324,12016115310645),(12013314973324,12016115310645)⟩,⟨(6810861157417,6819949937781),(6810861157417,6819949937781)⟩,⟨(45126673617499,45142971029008),(45155985655841,45172300681950)⟩⟩
private theorem minor310Cell12Weight15Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (271930423/2000000000 : ℝ)≤minorWeight p (228667/300000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (228667/300000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((271930423/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight15Corner0.range
    (RatInterval.point (228667/300000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight15Corner1 : MinorBoxPowers := ⟨⟨(4249356995596,4253974570814),(4249356995596,4253974570814)⟩,⟨(12013314973324,12016115310645),(12013314973324,12016115310645)⟩,⟨(12013314973324,12016115310645),(12013314973324,12016115310645)⟩,⟨(7821879056459,7828553864589),(7821879056459,7828553864589)⟩,⟨(57469480193965,57493566026468),(57504423404604,57528532261235)⟩⟩
private theorem minor310Cell12Weight15Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (271930423/2000000000 : ℝ)≤minorWeight p (228667/300000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (228667/300000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((271930423/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight15Corner1.range
    (RatInterval.point (228667/300000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight15Corner2 : MinorBoxPowers := ⟨⟨(7468581644820,7471348565230),(7468581644820,7471348565230)⟩,⟨(8228089263454,8230125980872),(8228089263454,8230125980872)⟩,⟨(12013314973324,12016115310645),(12013314973324,12016115310645)⟩,⟨(8369780662272,8374954012252),(8369780662272,8374954012252)⟩,⟨(55547417406246,55570244723392),(55573063555477,55595907561270)⟩⟩
private theorem minor310Cell12Weight15Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (271930423/2000000000 : ℝ)≤minorWeight p (273467/300000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (273467/300000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((271930423/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight15Corner2.range
    (RatInterval.point (273467/300000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight15Corner3 : MinorBoxPowers := ⟨⟨(7468581644820,7471348565230),(7468581644820,7471348565230)⟩,⟨(12013314973324,12016115310645),(12013314973324,12016115310645)⟩,⟨(12013314973324,12016115310645),(12013314973324,12016115310645)⟩,⟨(9612207701238,9613527840602),(9612207701238,9613527840602)⟩,⟨(68899441725912,68931314027149),(68930239862579,68962133795735)⟩⟩
private theorem minor310Cell12Weight15Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (271930423/2000000000 : ℝ)≤minorWeight p (273467/300000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (273467/300000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((271930423/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight15Corner3.range
    (RatInterval.point (273467/300000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight15 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(228667/300000:ℚ), (273467/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (271930423/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight15Corner0Sound p hp) (minor310Cell12Weight15Corner1Sound p hp) (minor310Cell12Weight15Corner2Sound p hp) (minor310Cell12Weight15Corner3Sound p hp)


private def minor310Cell12Weight16Corner0 : MinorBoxPowers := ⟨⟨(8228089263454,8230125980872),(8228089263454,8230125980872)⟩,⟨(8228089263454,8230125980872),(8228089263454,8230125980872)⟩,⟨(7468581644820,7471348565230),(7468581644820,7471348565230)⟩,⟨(8671347180197,8675640587598),(8671347180197,8675640587598)⟩,⟨(43386008699470,43401268376520),(43406879368697,43422151390379)⟩⟩
private theorem minor310Cell12Weight16Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (828822591/5000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (273467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (273467/300000:ℚ))
  have h0 : (((828822591/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (273467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight16Corner1 : MinorBoxPowers := ⟨⟨(8228089263454,8230125980872),(8228089263454,8230125980872)⟩,⟨(12013314973324,12016115310645),(12013314973324,12016115310645)⟩,⟨(7468581644820,7471348565230),(7468581644820,7471348565230)⟩,⟨(9958539358303,9958683021056),(9958539358303,9958683021056)⟩,⟨(55547417406246,55570244723392),(55573063555477,55595907561270)⟩⟩
private theorem minor310Cell12Weight16Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (828822591/5000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (273467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (273467/300000:ℚ))
  have h0 : (((828822591/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (273467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight16Corner2 : MinorBoxPowers := ⟨⟨(12013314973324,12016115310645),(12013314973324,12016115310645)⟩,⟨(8228089263454,8230125980872),(8228089263454,8230125980872)⟩,⟨(7468581644820,7471348565230),(7468581644820,7471348565230)⟩,⟨(9958539358303,9958683021056),(9958539358303,9958683021056)⟩,⟨(55547417406246,55570244723392),(55573063555477,55595907561270)⟩⟩
private theorem minor310Cell12Weight16Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (828822591/5000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (273467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (273467/300000:ℚ))
  have h0 : (((828822591/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (273467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight16Corner3 : MinorBoxPowers := ⟨⟨(12013314973324,12016115310645),(12013314973324,12016115310645)⟩,⟨(12013314973324,12016115310645),(12013314973324,12016115310645)⟩,⟨(7468581644820,7471348565230),(7468581644820,7471348565230)⟩,⟨(11431474887930,11436804926619),(11431474887930,11436804926619)⟩,⟨(68899441725912,68931314027149),(68930239862579,68962133795735)⟩⟩
private theorem minor310Cell12Weight16Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (828822591/5000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (273467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (273467/300000:ℚ))
  have h0 : (((828822591/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (273467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight16 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(228667/300000:ℚ), (273467/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (828822591/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(228667/300000:ℚ), (273467/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight16Corner0Sound p hp) (minor310Cell12Weight16Corner1Sound p hp) (minor310Cell12Weight16Corner2Sound p hp) (minor310Cell12Weight16Corner3Sound p hp)


private theorem minor310Cell12Weight17First (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(8533/300000:ℚ), (89333/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (89333/300000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (89333/300000 : ℝ)
  have h2 : (⟨(89333/300000:ℚ), (89333/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (89333/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(133951167/10000000000000:ℚ), (44140556703/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8533/300000:ℚ) (133951167,135872195)) (right:=powerIntervalFromScaled (89333/300000:ℚ) (219635922842,220702783515)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(569952863363/78125000000:ℚ), (73138414406231/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (72953966510464,73138414406231)) (right:=powerIntervalFromScaled (47/25:ℚ) (72953966510464,73138414406231)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(72954100461631/10000000000000:ℚ), (36679558594873/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(2617228354061/312500000000:ℚ), (21127425750647/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(109817961421/5000000000000:ℚ), (44140556703/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (89333/300000:ℚ) (219635922842,220702783515)) (right:=powerIntervalFromScaled (89333/300000:ℚ) (219635922842,220702783515)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(227762451987/2500000000000:ℚ), (183271591431/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(82834949372797/10000000000000:ℚ), (1044983164933/125000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (82834949372797/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell12Weight17Second (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((89333/300000 : ℝ)^p+(47/25 : ℝ)^p) (89333/300000 : ℝ) := by
  let v0 : ℝ := (89333/300000 : ℝ)
  have h0 : (⟨(89333/300000:ℚ), (89333/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (89333/300000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(109817961421/5000000000000:ℚ), (44140556703/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (89333/300000:ℚ) (219635922842,220702783515)) (right:=powerIntervalFromScaled (89333/300000:ℚ) (219635922842,220702783515)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(569952863363/78125000000:ℚ), (73138414406231/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (72953966510464,73138414406231)) (right:=powerIntervalFromScaled (47/25:ℚ) (72953966510464,73138414406231)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(36586801216653/5000000000000:ℚ), (36679558594873/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(16800659118687/2000000000000:ℚ), (21127425750647/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(227762451987/2500000000000:ℚ), (183271591431/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(2077173440907/250000000000:ℚ), (1044983164933/125000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (2077173440907/250000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell12Weight17Data : MinorBoxPowers := ⟨⟨(219635922842,220702783515),(219635922842,220702783515)⟩,⟨(219635922842,220702783515),(219635922842,220702783515)⟩,⟨(72953966510464,73138414406231),(72953966510464,73138414406231)⟩,⟨(613541706650,619516624127),(613541706650,619516624127)⟩,⟨(285973678877315,286203558605020),(287197811657221,287428969595055)⟩⟩

private theorem minor310Cell12Weight17 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(8533/300000:ℚ), (89333/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(8533/300000:ℚ), (89333/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(4332683/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(8533/300000:ℚ), (89333/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(8533/300000:ℚ), (89333/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell12Weight17First p hp y hy)
  have boundY : minorWeight p (89333/300000 : ℝ) y (47/25 : ℝ)≤minorWeight p (89333/300000 : ℝ) (89333/300000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (89333/300000 : ℝ) y,minorWeight_swap p (89333/300000 : ℝ) (89333/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(89333/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell12Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell12Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (89333/300000:ℚ)) (RatInterval.point_contains (89333/300000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell12Weight17Data.range (RatInterval.point (89333/300000:ℚ)) (RatInterval.point (89333/300000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((4332683/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell12Weight18First (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(8533/300000 : ℝ)^p) (89333/300000 : ℝ) := by
  let v0 : ℝ := (8533/300000 : ℝ)
  have h0 : (⟨(8533/300000:ℚ), (8533/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8533/300000:ℚ)
  let v2 : ℝ := (89333/300000 : ℝ)
  have h2 : (⟨(89333/300000:ℚ), (89333/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (89333/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(569952863363/78125000000:ℚ), (106809684849461/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (72953966510464,73138414406231)) (right:=powerIntervalFromScaled (53/25:ℚ) (106489132764276,106809684849461)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(133951167/10000000000000:ℚ), (27174439/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8533/300000:ℚ) (133951167,135872195)) (right:=powerIntervalFromScaled (8533/300000:ℚ) (133951167,135872195)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(72954100461631/10000000000000:ℚ), (13351227590207/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(2617228354061/312500000000:ℚ), (30761228367837/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(109817961421/5000000000000:ℚ), (44140556703/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (89333/300000:ℚ) (219635922842,220702783515)) (right:=powerIntervalFromScaled (89333/300000:ℚ) (219635922842,220702783515)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(227762451987/2500000000000:ℚ), (183271591431/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(82834949372797/10000000000000:ℚ), (610669318317/50000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (82834949372797/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell12Weight18Second (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((89333/300000 : ℝ)^p+(8533/300000 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (89333/300000 : ℝ)
  have h0 : (⟨(89333/300000:ℚ), (89333/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (89333/300000:ℚ)
  let v2 : ℝ := (8533/300000 : ℝ)
  have h2 : (⟨(8533/300000:ℚ), (8533/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8533/300000:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(109817961421/5000000000000:ℚ), (44140556703/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (89333/300000:ℚ) (219635922842,220702783515)) (right:=powerIntervalFromScaled (89333/300000:ℚ) (219635922842,220702783515)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(133951167/10000000000000:ℚ), (27174439/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8533/300000:ℚ) (133951167,135872195)) (right:=powerIntervalFromScaled (8533/300000:ℚ) (133951167,135872195)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(219769874009/10000000000000:ℚ), (22083865571/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(126147907681/5000000000000:ℚ), (127203065689/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(569952863363/78125000000:ℚ), (73138414406231/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (72953966510464,73138414406231)) (right:=powerIntervalFromScaled (47/25:ℚ) (72953966510464,73138414406231)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(75653263271351/2500000000000:ℚ), (18979418538417/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-30341840079931/1000000000000:ℚ), (-151179323477013/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-151179323477013/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell12Weight18Data : MinorBoxPowers := ⟨⟨(219635922842,220702783515),(219635922842,220702783515)⟩,⟨(72953966510464,73138414406231),(72953966510464,73138414406231)⟩,⟨(133951167,135872195),(133951167,135872195)⟩,⟨(5125684697428,5137592962499),(5125684697428,5137592962499)⟩,⟨(284536277065182,284764657497224),(285750935049155,285980582328096)⟩⟩

private theorem minor310Cell12Weight18 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(8533/300000:ℚ), (89333/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(8533/300000:ℚ), (89333/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(8533/300000 : ℝ)^p) : minorWeight p x y z≤(180560209/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(8533/300000:ℚ), (89333/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(8533/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell12Weight18First p hp y hy)
  have boundY : minorWeight p (89333/300000 : ℝ) y (8533/300000 : ℝ)≤minorWeight p (89333/300000 : ℝ) (47/25 : ℝ) (8533/300000 : ℝ) := by
    rw [minorWeight_swap p (89333/300000 : ℝ) y,minorWeight_swap p (89333/300000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(89333/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell12Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell12Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (89333/300000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (8533/300000:ℚ))
  have exactUpper : ((minor310Cell12Weight18Data.range (RatInterval.point (89333/300000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (8533/300000:ℚ))).hi:ℝ)≤
      (((180560209/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell12Weight19Corner0 : MinorBoxPowers := ⟨⟨(9038698958566,9039858347568),(9038698958566,9039858347568)⟩,⟨(9038698958566,9039858347568),(9038698958566,9039858347568)⟩,⟨(26190489634445,26222550535971),(26190489634445,26222550535971)⟩,⟨(9287845634328,9290228480960),(9287845634328,9290228480960)⟩,⟨(122163011862595,122236297171686),(122322666323179,122396085713215)⟩⟩
private theorem minor310Cell12Weight19Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (627452417/10000000000 : ℝ)≤minorWeight p (290533/300000 : ℝ) (290533/300000 : ℝ) (407333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (290533/300000:ℚ))
    (RatInterval.point_contains (290533/300000:ℚ)) (RatInterval.point_contains (407333/300000:ℚ))
  have h0 : (((627452417/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight19Corner0.range
    (RatInterval.point (290533/300000:ℚ)) (RatInterval.point (290533/300000:ℚ))
    (RatInterval.point (407333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight19Corner1 : MinorBoxPowers := ⟨⟨(9038698958566,9039858347568),(9038698958566,9039858347568)⟩,⟨(26190489634445,26222550535971),(26190489634445,26222550535971)⟩,⟨(26190489634445,26222550535971),(26190489634445,26222550535971)⟩,⟨(13693048079293,13708052002292),(13693048079293,13708052002292)⟩,⟨(211933552985464,212088687720398),(212312650509532,212468153730427)⟩⟩
private theorem minor310Cell12Weight19Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (627452417/10000000000 : ℝ)≤minorWeight p (290533/300000 : ℝ) (407333/300000 : ℝ) (407333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (290533/300000:ℚ))
    (RatInterval.point_contains (407333/300000:ℚ)) (RatInterval.point_contains (407333/300000:ℚ))
  have h0 : (((627452417/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight19Corner1.range
    (RatInterval.point (290533/300000:ℚ)) (RatInterval.point (407333/300000:ℚ))
    (RatInterval.point (407333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight19Corner2 : MinorBoxPowers := ⟨⟨(26190489634445,26222550535971),(26190489634445,26222550535971)⟩,⟨(9038698958566,9039858347568),(9038698958566,9039858347568)⟩,⟨(26190489634445,26222550535971),(26190489634445,26222550535971)⟩,⟨(13693048079293,13708052002292),(13693048079293,13708052002292)⟩,⟨(211933552985464,212088687720398),(212312650509532,212468153730427)⟩⟩
private theorem minor310Cell12Weight19Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (627452417/10000000000 : ℝ)≤minorWeight p (407333/300000 : ℝ) (290533/300000 : ℝ) (407333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (407333/300000:ℚ))
    (RatInterval.point_contains (290533/300000:ℚ)) (RatInterval.point_contains (407333/300000:ℚ))
  have h0 : (((627452417/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight19Corner2.range
    (RatInterval.point (407333/300000:ℚ)) (RatInterval.point (290533/300000:ℚ))
    (RatInterval.point (407333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight19Corner3 : MinorBoxPowers := ⟨⟨(26190489634445,26222550535971),(26190489634445,26222550535971)⟩,⟨(26190489634445,26222550535971),(26190489634445,26222550535971)⟩,⟨(26190489634445,26222550535971),(26190489634445,26222550535971)⟩,⟨(20182449343000,20231891990426),(20182449343000,20231891990426)⟩,⟨(320728909837397,320995549569334),(321389701858819,321657049578610)⟩⟩
private theorem minor310Cell12Weight19Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (627452417/10000000000 : ℝ)≤minorWeight p (407333/300000 : ℝ) (407333/300000 : ℝ) (407333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (407333/300000:ℚ))
    (RatInterval.point_contains (407333/300000:ℚ)) (RatInterval.point_contains (407333/300000:ℚ))
  have h0 : (((627452417/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight19Corner3.range
    (RatInterval.point (407333/300000:ℚ)) (RatInterval.point (407333/300000:ℚ))
    (RatInterval.point (407333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight19 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(290533/300000:ℚ), (407333/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(290533/300000:ℚ), (407333/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(290533/300000:ℚ), (407333/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (627452417/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(290533/300000:ℚ), (407333/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight19Corner0Sound p hp) (minor310Cell12Weight19Corner1Sound p hp) (minor310Cell12Weight19Corner2Sound p hp) (minor310Cell12Weight19Corner3Sound p hp)


private def minor310Cell12Weight20Corner0 : MinorBoxPowers := ⟨⟨(3963319042208,3967976681384),(3963319042208,3967976681384)⟩,⟨(7821296348481,7823735770105),(7821296348481,7823735770105)⟩,⟨(12556651631458,12560284578323),(12556651631458,12560284578323)⟩,⟨(6517679401064,6527374109376),(6517679401064,6527374109376)⟩,⟨(44664225834817,44680245951822),(44697353835150,44713393778445)⟩⟩
private theorem minor310Cell12Weight20Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (321289241/2500000000 : ℝ)≤minorWeight p (223667/300000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (223667/300000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((321289241/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight20Corner0.range
    (RatInterval.point (223667/300000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight20Corner1 : MinorBoxPowers := ⟨⟨(3963319042208,3967976681384),(3963319042208,3967976681384)⟩,⟨(12556651631458,12560284578323),(12556651631458,12560284578323)⟩,⟨(12556651631458,12560284578323),(12556651631458,12560284578323)⟩,⟨(7749617524071,7756480630419),(7749617524071,7756480630419)⟩,⟨(60233431675525,60259354165358),(60274991395416,60300941737512)⟩⟩
private theorem minor310Cell12Weight20Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (321289241/2500000000 : ℝ)≤minorWeight p (223667/300000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (223667/300000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((321289241/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight20Corner1.range
    (RatInterval.point (223667/300000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight20Corner2 : MinorBoxPowers := ⟨⟨(7907525866593,7909882119863),(7907525866593,7909882119863)⟩,⟨(7821296348481,7823735770105),(7821296348481,7823735770105)⟩,⟨(12556651631458,12560284578323),(12556651631458,12560284578323)⟩,⟨(8389400636017,8394517866503),(8389400636017,8394517866503)⟩,⟨(57501922145838,57526029354217),(57530751364321,57554877571843)⟩⟩
private theorem minor310Cell12Weight20Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (321289241/2500000000 : ℝ)≤minorWeight p (278467/300000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (278467/300000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((321289241/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight20Corner2.range
    (RatInterval.point (278467/300000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight20Corner3 : MinorBoxPowers := ⟨⟨(7907525866593,7909882119863),(7907525866593,7909882119863)⟩,⟨(12556651631458,12560284578323),(12556651631458,12560284578323)⟩,⟨(12556651631458,12560284578323),(12556651631458,12560284578323)⟩,⟨(9975121847006,9975208122316),(9975121847006,9975208122316)⟩,⟨(74606508926938,74642444612816),(74643086691218,74679048766683)⟩⟩
private theorem minor310Cell12Weight20Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (321289241/2500000000 : ℝ)≤minorWeight p (278467/300000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (278467/300000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((321289241/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight20Corner3.range
    (RatInterval.point (278467/300000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight20 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(223667/300000:ℚ), (278467/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (321289241/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight20Corner0Sound p hp) (minor310Cell12Weight20Corner1Sound p hp) (minor310Cell12Weight20Corner2Sound p hp) (minor310Cell12Weight20Corner3Sound p hp)


private def minor310Cell12Weight21Corner0 : MinorBoxPowers := ⟨⟨(7821296348481,7823735770105),(7821296348481,7823735770105)⟩,⟨(7821296348481,7823735770105),(7821296348481,7823735770105)⟩,⟨(7907525866593,7909882119863),(7907525866593,7909882119863)⟩,⟨(8355848404762,8361061508858),(8355848404762,8361061508858)⟩,⟨(42249164168694,42263755090599),(42271002936050,42285606636262)⟩⟩
private theorem minor310Cell12Weight21Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (1580938793/10000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (278467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (278467/300000:ℚ))
  have h0 : (((1580938793/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (278467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight21Corner1 : MinorBoxPowers := ⟨⟨(7821296348481,7823735770105),(7821296348481,7823735770105)⟩,⟨(12556651631458,12560284578323),(12556651631458,12560284578323)⟩,⟨(7907525866593,7909882119863),(7907525866593,7909882119863)⟩,⟨(9935227746160,9935451922397),(9935227746160,9935451922397)⟩,⟨(57501922145838,57526029354217),(57530751364321,57554877571843)⟩⟩
private theorem minor310Cell12Weight21Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (1580938793/10000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (278467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (278467/300000:ℚ))
  have h0 : (((1580938793/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (278467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight21Corner2 : MinorBoxPowers := ⟨⟨(12556651631458,12560284578323),(12556651631458,12560284578323)⟩,⟨(7821296348481,7823735770105),(7821296348481,7823735770105)⟩,⟨(7907525866593,7909882119863),(7907525866593,7909882119863)⟩,⟨(9935227746160,9935451922397),(9935227746160,9935451922397)⟩,⟨(57501922145838,57526029354217),(57530751364321,57554877571843)⟩⟩
private theorem minor310Cell12Weight21Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (1580938793/10000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (278467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (278467/300000:ℚ))
  have h0 : (((1580938793/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (278467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight21Corner3 : MinorBoxPowers := ⟨⟨(12556651631458,12560284578323),(12556651631458,12560284578323)⟩,⟨(12556651631458,12560284578323),(12556651631458,12560284578323)⟩,⟨(7907525866593,7909882119863),(7907525866593,7909882119863)⟩,⟨(11806300527470,11813133219582),(11806300527470,11813133219582)⟩,⟨(74606508926938,74642444612816),(74643086691218,74679048766683)⟩⟩
private theorem minor310Cell12Weight21Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (1580938793/10000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (278467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (278467/300000:ℚ))
  have h0 : (((1580938793/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (278467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight21 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(223667/300000:ℚ), (278467/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1580938793/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(223667/300000:ℚ), (278467/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight21Corner0Sound p hp) (minor310Cell12Weight21Corner1Sound p hp) (minor310Cell12Weight21Corner2Sound p hp) (minor310Cell12Weight21Corner3Sound p hp)


private theorem minor310Cell12Weight22First (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (98833/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (98833/300000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (98833/300000 : ℝ)
  have h2 : (⟨(98833/300000:ℚ), (98833/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (98833/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (303370758669/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (98833/300000:ℚ) (302026354396,303370758669)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(554812948123/80000000000:ℚ), (8690310642197/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (69351618515375,69522485137576)) (right:=powerIntervalFromScaled (37/20:ℚ) (69351618515375,69522485137576)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(554812948123/80000000000:ℚ), (13965171179249/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(1592313161113/200000000000:ℚ), (3217575439699/400000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(75506588599/2500000000000:ℚ), (303370758669/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (98833/300000:ℚ) (302026354396,303370758669)) (right:=powerIntervalFromScaled (98833/300000:ℚ) (302026354396,303370758669)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(626402659017/5000000000000:ℚ), (629797694997/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(9794507833207/1250000000000:ℚ), (79186580674441/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9794507833207/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell12Weight22Second (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((98833/300000 : ℝ)^p+(37/20 : ℝ)^p) (98833/300000 : ℝ) := by
  let v0 : ℝ := (98833/300000 : ℝ)
  have h0 : (⟨(98833/300000:ℚ), (98833/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (98833/300000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(75506588599/2500000000000:ℚ), (303370758669/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (98833/300000:ℚ) (302026354396,303370758669)) (right:=powerIntervalFromScaled (98833/300000:ℚ) (302026354396,303370758669)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(554812948123/80000000000:ℚ), (8690310642197/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (69351618515375,69522485137576)) (right:=powerIntervalFromScaled (37/20:ℚ) (69351618515375,69522485137576)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(69653644869771/10000000000000:ℚ), (13965171179249/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(79962384310497/10000000000000:ℚ), (3217575439699/400000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(626402659017/5000000000000:ℚ), (629797694997/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(78702788920503/10000000000000:ℚ), (79186580674441/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (78702788920503/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell12Weight22Data : MinorBoxPowers := ⟨⟨(302026354396,303370758669),(302026354396,303370758669)⟩,⟨(302026354396,303370758669),(302026354396,303370758669)⟩,⟨(69351618515375,69522485137576),(69351618515375,69522485137576)⟩,⟨(774402572501,781312083856),(774402572501,781312083856)⟩,⟨(263801772094381,264008723530011),(264903751767968,265111832518759)⟩⟩

private theorem minor310Cell12Weight22 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (98833/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (98833/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(14808697/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (98833/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (98833/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell12Weight22First p hp y hy)
  have boundY : minorWeight p (98833/300000 : ℝ) y (37/20 : ℝ)≤minorWeight p (98833/300000 : ℝ) (98833/300000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (98833/300000 : ℝ) y,minorWeight_swap p (98833/300000 : ℝ) (98833/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(98833/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell12Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell12Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (98833/300000:ℚ)) (RatInterval.point_contains (98833/300000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell12Weight22Data.range (RatInterval.point (98833/300000:ℚ)) (RatInterval.point (98833/300000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((14808697/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell12Weight23First (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (98833/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (98833/300000 : ℝ)
  have h2 : (⟨(98833/300000:ℚ), (98833/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (98833/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(554812948123/80000000000:ℚ), (111646734634919/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (69351618515375,69522485137576)) (right:=powerIntervalFromScaled (43/20:ℚ) (111305409508222,111646734634919)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(554812948123/80000000000:ℚ), (111646734634921/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(1592313161113/200000000000:ℚ), (128617038299429/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(75506588599/2500000000000:ℚ), (303370758669/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (98833/300000:ℚ) (302026354396,303370758669)) (right:=powerIntervalFromScaled (98833/300000:ℚ) (302026354396,303370758669)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(626402659017/5000000000000:ℚ), (629797694997/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(9794507833207/1250000000000:ℚ), (25472846596279/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9794507833207/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell12Weight23Second (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((98833/300000 : ℝ)^p+(0 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (98833/300000 : ℝ)
  have h0 : (⟨(98833/300000:ℚ), (98833/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (98833/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(75506588599/2500000000000:ℚ), (303370758669/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (98833/300000:ℚ) (302026354396,303370758669)) (right:=powerIntervalFromScaled (98833/300000:ℚ) (302026354396,303370758669)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(75506588599/2500000000000:ℚ), (303370758671/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(173363127423/5000000000000:ℚ), (349483113989/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(554812948123/80000000000:ℚ), (8690310642197/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (69351618515375,69522485137576)) (right:=powerIntervalFromScaled (37/20:ℚ) (69351618515375,69522485137576)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(11506820544071/400000000000:ℚ), (18041084893201/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-28831063203637/1000000000000:ℚ), (-143660515243893/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-143660515243893/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell12Weight23Data : MinorBoxPowers := ⟨⟨(302026354396,303370758669),(302026354396,303370758669)⟩,⟨(69351618515375,69522485137576),(69351618515375,69522485137576)⟩,⟨(0,2),(0,2)⟩,⟨(5652820884638,5664028302536),(5652820884638,5664028302536)⟩,⟨(261888519064145,262093512412423),(262978735937069,263184844640524)⟩⟩

private theorem minor310Cell12Weight23 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (98833/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (98833/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(27034539/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (98833/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell12Weight23First p hp y hy)
  have boundY : minorWeight p (98833/300000 : ℝ) y (0 : ℝ)≤minorWeight p (98833/300000 : ℝ) (37/20 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (98833/300000 : ℝ) y,minorWeight_swap p (98833/300000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(98833/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell12Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell12Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (98833/300000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell12Weight23Data.range (RatInterval.point (98833/300000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((27034539/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell12Weight24Corner0 : MinorBoxPowers := ⟨⟨(7735711050464,7738231827285),(7735711050464,7738231827285)⟩,⟨(7735711050464,7738231827285),(7735711050464,7738231827285)⟩,⟨(29130187998269,29169790120278),(29130187998269,29169790120278)⟩,⟨(8288914059882,8294317029732),(8288914059882,8294317029732)⟩,⟨(123716344290186,123790936233371),(123924744429588,123999512032211)⟩⟩
private theorem minor310Cell12Weight24Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (17524023/312500000 : ℝ)≤minorWeight p (276533/300000 : ℝ) (276533/300000 : ℝ) (421333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (276533/300000:ℚ))
    (RatInterval.point_contains (276533/300000:ℚ)) (RatInterval.point_contains (421333/300000:ℚ))
  have h0 : (((17524023/312500000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight24Corner0.range
    (RatInterval.point (276533/300000:ℚ)) (RatInterval.point (276533/300000:ℚ))
    (RatInterval.point (421333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight24Corner1 : MinorBoxPowers := ⟨⟨(7735711050464,7738231827285),(7735711050464,7738231827285)⟩,⟨(29130187998269,29169790120278),(29130187998269,29169790120278)⟩,⟨(29130187998269,29169790120278),(29130187998269,29169790120278)⟩,⟨(13450089096151,13463986915967),(13450089096151,13463986915967)⟩,⟨(239169932472896,239351938227097),(239668403711604,239850908456911)⟩⟩
private theorem minor310Cell12Weight24Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (17524023/312500000 : ℝ)≤minorWeight p (276533/300000 : ℝ) (421333/300000 : ℝ) (421333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (276533/300000:ℚ))
    (RatInterval.point_contains (421333/300000:ℚ)) (RatInterval.point_contains (421333/300000:ℚ))
  have h0 : (((17524023/312500000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight24Corner1.range
    (RatInterval.point (276533/300000:ℚ)) (RatInterval.point (421333/300000:ℚ))
    (RatInterval.point (421333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight24Corner2 : MinorBoxPowers := ⟨⟨(29130187998269,29169790120278),(29130187998269,29169790120278)⟩,⟨(7735711050464,7738231827285),(7735711050464,7738231827285)⟩,⟨(29130187998269,29169790120278),(29130187998269,29169790120278)⟩,⟨(13450089096151,13463986915967),(13450089096151,13463986915967)⟩,⟨(239169932472896,239351938227097),(239668403711604,239850908456911)⟩⟩
private theorem minor310Cell12Weight24Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (17524023/312500000 : ℝ)≤minorWeight p (421333/300000 : ℝ) (276533/300000 : ℝ) (421333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (421333/300000:ℚ))
    (RatInterval.point_contains (276533/300000:ℚ)) (RatInterval.point_contains (421333/300000:ℚ))
  have h0 : (((17524023/312500000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight24Corner2.range
    (RatInterval.point (421333/300000:ℚ)) (RatInterval.point (276533/300000:ℚ))
    (RatInterval.point (421333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight24Corner3 : MinorBoxPowers := ⟨⟨(29130187998269,29169790120278),(29130187998269,29169790120278)⟩,⟨(29130187998269,29169790120278),(29130187998269,29169790120278)⟩,⟨(29130187998269,29169790120278),(29130187998269,29169790120278)⟩,⟨(21810704370956,21870047434882),(21810704370956,21870047434882)⟩,⟨(383584957539441,383920316612722),(384462668147115,384799005324531)⟩⟩
private theorem minor310Cell12Weight24Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (17524023/312500000 : ℝ)≤minorWeight p (421333/300000 : ℝ) (421333/300000 : ℝ) (421333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (421333/300000:ℚ))
    (RatInterval.point_contains (421333/300000:ℚ)) (RatInterval.point_contains (421333/300000:ℚ))
  have h0 : (((17524023/312500000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight24Corner3.range
    (RatInterval.point (421333/300000:ℚ)) (RatInterval.point (421333/300000:ℚ))
    (RatInterval.point (421333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight24 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(276533/300000:ℚ), (421333/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(276533/300000:ℚ), (421333/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(276533/300000:ℚ), (421333/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (17524023/312500000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(276533/300000:ℚ), (421333/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight24Corner0Sound p hp) (minor310Cell12Weight24Corner1Sound p hp) (minor310Cell12Weight24Corner2Sound p hp) (minor310Cell12Weight24Corner3Sound p hp)


private def minor310Cell12Weight25Corner0 : MinorBoxPowers := ⟨⟨(3690715754389,3695387204638),(3690715754389,3695387204638)⟩,⟨(7428454516958,7431257375979),(7428454516958,7431257375979)⟩,⟨(13116519689540,13121041874720),(13116519689540,13121041874720)⟩,⟨(6231639173188,6241881006910),(6231639173188,6241881006910)⟩,⟨(44338797007146,44354622676915),(44375726169749,44391573876364)⟩⟩
private theorem minor310Cell12Weight25Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (1212146733/10000000000 : ℝ)≤minorWeight p (72889/100000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (72889/100000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1212146733/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight25Corner0.range
    (RatInterval.point (72889/100000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight25Corner1 : MinorBoxPowers := ⟨⟨(3690715754389,3695387204638),(3690715754389,3695387204638)⟩,⟨(13116519689540,13121041874720),(13116519689540,13121041874720)⟩,⟨(13116519689540,13121041874720),(13116519689540,13121041874720)⟩,⟨(7671882458899,7678945520305),(7671882458899,7678945520305)⟩,⟨(63214973027620,63242910833131),(63263726642142,63291697686358)⟩⟩
private theorem minor310Cell12Weight25Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (1212146733/10000000000 : ℝ)≤minorWeight p (72889/100000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (72889/100000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1212146733/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight25Corner1.range
    (RatInterval.point (72889/100000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight25Corner2 : MinorBoxPowers := ⟨⟨(8363762822986,8365659496489),(8363762822986,8365659496489)⟩,⟨(7428454516958,7431257375979),(7428454516958,7431257375979)⟩,⟨(13116519689540,13121041874720),(13116519689540,13121041874720)⟩,⟨(8403397112804,8408474211711),(8403397112804,8408474211711)⟩,⟨(59649499187217,59675031069587),(59681513930217,59707067192679)⟩⟩
private theorem minor310Cell12Weight25Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (1212146733/10000000000 : ℝ)≤minorWeight p (94489/100000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (94489/100000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1212146733/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight25Corner2.range
    (RatInterval.point (94489/100000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight25Corner3 : MinorBoxPowers := ⟨⟨(8363762822986,8365659496489),(8363762822986,8365659496489)⟩,⟨(13116519689540,13121041874720),(13116519689540,13121041874720)⟩,⟨(13116519689540,13121041874720),(13116519689540,13121041874720)⟩,⟨(10344352176710,10345572507195),(10344352176710,10345572507195)⟩,⟨(80693893806025,80734278966351),(80736830003413,80777246948496)⟩⟩
private theorem minor310Cell12Weight25Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (1212146733/10000000000 : ℝ)≤minorWeight p (94489/100000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (94489/100000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1212146733/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight25Corner3.range
    (RatInterval.point (94489/100000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight25 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(72889/100000:ℚ), (94489/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1212146733/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight25Corner0Sound p hp) (minor310Cell12Weight25Corner1Sound p hp) (minor310Cell12Weight25Corner2Sound p hp) (minor310Cell12Weight25Corner3Sound p hp)


private def minor310Cell12Weight26Corner0 : MinorBoxPowers := ⟨⟨(7428454516958,7431257375979),(7428454516958,7431257375979)⟩,⟨(7428454516958,7431257375979),(7428454516958,7431257375979)⟩,⟨(8363762822986,8365659496489),(8363762822986,8365659496489)⟩,⟨(8046951205780,8053024804203),(8046951205780,8053024804203)⟩,⟨(41259603010836,41273617782197),(41282032072753,41296059840433)⟩⟩
private theorem minor310Cell12Weight26Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (301767307/2000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (94489/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (94489/100000:ℚ))
  have h0 : (((301767307/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (94489/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight26Corner1 : MinorBoxPowers := ⟨⟨(7428454516958,7431257375979),(7428454516958,7431257375979)⟩,⟨(13116519689540,13121041874720),(13116519689540,13121041874720)⟩,⟨(8363762822986,8365659496489),(8363762822986,8365659496489)⟩,⟨(9906745574881,9907067865709),(9906745574881,9907067865709)⟩,⟨(59649499187217,59675031069587),(59681513930217,59707067192679)⟩⟩
private theorem minor310Cell12Weight26Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (301767307/2000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (94489/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (94489/100000:ℚ))
  have h0 : (((301767307/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (94489/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight26Corner2 : MinorBoxPowers := ⟨⟨(13116519689540,13121041874720),(13116519689540,13121041874720)⟩,⟨(7428454516958,7431257375979),(7428454516958,7431257375979)⟩,⟨(8363762822986,8365659496489),(8363762822986,8365659496489)⟩,⟨(9906745574881,9907067865709),(9906745574881,9907067865709)⟩,⟨(59649499187217,59675031069587),(59681513930217,59707067192679)⟩⟩
private theorem minor310Cell12Weight26Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (301767307/2000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (94489/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (94489/100000:ℚ))
  have h0 : (((301767307/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (94489/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight26Corner3 : MinorBoxPowers := ⟨⟨(13116519689540,13121041874720),(13116519689540,13121041874720)⟩,⟨(13116519689540,13121041874720),(13116519689540,13121041874720)⟩,⟨(8363762822986,8365659496489),(8363762822986,8365659496489)⟩,⟨(12187966147145,12196371691052),(12187966147145,12196371691052)⟩,⟨(80693893806025,80734278966351),(80736830003413,80777246948496)⟩⟩
private theorem minor310Cell12Weight26Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (301767307/2000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (94489/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (94489/100000:ℚ))
  have h0 : (((301767307/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (94489/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight26 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(72889/100000:ℚ), (94489/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (301767307/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(72889/100000:ℚ), (94489/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight26Corner0Sound p hp) (minor310Cell12Weight26Corner1Sound p hp) (minor310Cell12Weight26Corner2Sound p hp) (minor310Cell12Weight26Corner3Sound p hp)


private theorem minor310Cell12Weight27First (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (36111/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (36111/100000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (36111/100000 : ℝ)
  have h2 : (⟨(36111/100000:ℚ), (36111/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36111/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (404994564019/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (36111/100000:ℚ) (403347855320,404994564019)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(65872588463139/10000000000000:ℚ), (16507641308423/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (65872588463139,66030565233692)) (right:=powerIntervalFromScaled (91/50:ℚ) (65872588463139,66030565233692)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(65872588463139/10000000000000:ℚ), (66435559797711/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(75621731555683/10000000000000:ℚ), (19133441221741/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(10083696383/250000000000:ℚ), (404994564019/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36111/100000:ℚ) (403347855320,404994564019)) (right:=powerIntervalFromScaled (36111/100000:ℚ) (403347855320,404994564019)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1673086903867/10000000000000:ℚ), (1681537429807/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(18485048531469/2500000000000:ℚ), (74860677983097/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (18485048531469/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell12Weight27Second (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((36111/100000 : ℝ)^p+(91/50 : ℝ)^p) (36111/100000 : ℝ) := by
  let v0 : ℝ := (36111/100000 : ℝ)
  have h0 : (⟨(36111/100000:ℚ), (36111/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36111/100000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(10083696383/250000000000:ℚ), (404994564019/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36111/100000:ℚ) (403347855320,404994564019)) (right:=powerIntervalFromScaled (36111/100000:ℚ) (403347855320,404994564019)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(65872588463139/10000000000000:ℚ), (16507641308423/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (65872588463139,66030565233692)) (right:=powerIntervalFromScaled (91/50:ℚ) (65872588463139,66030565233692)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(66275936318459/10000000000000:ℚ), (66435559797711/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7608477489359/1000000000000:ℚ), (19133441221741/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1673086903867/10000000000000:ℚ), (1681537429807/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(74403237463783/10000000000000:ℚ), (74860677983097/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (74403237463783/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell12Weight27Data : MinorBoxPowers := ⟨⟨(403347855320,404994564019),(403347855320,404994564019)⟩,⟨(403347855320,404994564019),(403347855320,404994564019)⟩,⟨(65872588463139,66030565233692),(65872588463139,66030565233692)⟩,⟨(956756547843,964584606798),(956756547843,964584606798)⟩,⟨(243349940849093,243536138637905),(244340922879692,244528117038264)⟩⟩

private theorem minor310Cell12Weight27 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (36111/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (36111/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(39637759/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (36111/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (36111/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell12Weight27First p hp y hy)
  have boundY : minorWeight p (36111/100000 : ℝ) y (91/50 : ℝ)≤minorWeight p (36111/100000 : ℝ) (36111/100000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (36111/100000 : ℝ) y,minorWeight_swap p (36111/100000 : ℝ) (36111/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(36111/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell12Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell12Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (36111/100000:ℚ)) (RatInterval.point_contains (36111/100000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell12Weight27Data.range (RatInterval.point (36111/100000:ℚ)) (RatInterval.point (36111/100000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((39637759/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell12Weight28First (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (36111/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (36111/100000 : ℝ)
  have h2 : (⟨(36111/100000:ℚ), (36111/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36111/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(65872588463139/10000000000000:ℚ), (11663123324839/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (65872588463139,66030565233692)) (right:=powerIntervalFromScaled (109/50:ℚ) (116268224859356,116631233248390)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(65872588463139/10000000000000:ℚ), (14578904156049/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(75621731555683/10000000000000:ℚ), (33589795175537/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(10083696383/250000000000:ℚ), (404994564019/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36111/100000:ℚ) (403347855320,404994564019)) (right:=powerIntervalFromScaled (36111/100000:ℚ) (403347855320,404994564019)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1673086903867/10000000000000:ℚ), (1681537429807/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(18485048531469/2500000000000:ℚ), (132686093798281/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (18485048531469/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell12Weight28Second (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((36111/100000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (36111/100000 : ℝ)
  have h0 : (⟨(36111/100000:ℚ), (36111/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36111/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(10083696383/250000000000:ℚ), (404994564019/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36111/100000:ℚ) (403347855320,404994564019)) (right:=powerIntervalFromScaled (36111/100000:ℚ) (403347855320,404994564019)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(10083696383/250000000000:ℚ), (404994564021/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(463043337907/10000000000000:ℚ), (466553737753/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(65872588463139/10000000000000:ℚ), (16507641308423/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (65872588463139,66030565233692)) (right:=powerIntervalFromScaled (91/50:ℚ) (65872588463139,66030565233692)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(2732394969451/100000000000:ℚ), (27415890685029/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-273695863512383/10000000000000:ℚ), (-272772943207347/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-272772943207347/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell12Weight28Data : MinorBoxPowers := ⟨⟨(403347855320,404994564019),(403347855320,404994564019)⟩,⟨(65872588463139,66030565233692),(65872588463139,66030565233692)⟩,⟨(0,2),(0,2)⟩,⟨(6165992051152,6176353105766),(6165992051152,6176353105766)⟩,⟨(240878583538820,241062300759779),(241855390986527,242040087931999)⟩⟩

private theorem minor310Cell12Weight28 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (36111/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (36111/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(16025587/625000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (36111/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell12Weight28First p hp y hy)
  have boundY : minorWeight p (36111/100000 : ℝ) y (0 : ℝ)≤minorWeight p (36111/100000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (36111/100000 : ℝ) y,minorWeight_swap p (36111/100000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(36111/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell12Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell12Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (36111/100000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell12Weight28Data.range (RatInterval.point (36111/100000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((16025587/625000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell12Weight29Corner0 : MinorBoxPowers := ⟨⟨(6567218440151,6570723792469),(6567218440151,6570723792469)⟩,⟨(6567218440151,6570723792469),(6567218440151,6570723792469)⟩,⟨(32287368802517,32335490694603),(32287368802517,32335490694603)⟩,⟨(7353808864798,7361661373677),(7353808864798,7361661373677)⟩,⟨(127567740346066,127645592064497),(127828342471264,127906415777082)⟩⟩
private theorem minor310Cell12Weight29Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (241634437/5000000000 : ℝ)≤minorWeight p (87511/100000 : ℝ) (87511/100000 : ℝ) (145111/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (87511/100000:ℚ))
    (RatInterval.point_contains (87511/100000:ℚ)) (RatInterval.point_contains (145111/100000:ℚ))
  have h0 : (((241634437/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight29Corner0.range
    (RatInterval.point (87511/100000:ℚ)) (RatInterval.point (87511/100000:ℚ))
    (RatInterval.point (145111/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight29Corner1 : MinorBoxPowers := ⟨⟨(6567218440151,6570723792469),(6567218440151,6570723792469)⟩,⟨(32287368802517,32335490694603),(32287368802517,32335490694603)⟩,⟨(32287368802517,32335490694603),(32287368802517,32335490694603)⟩,⟨(13155879981504,13168458965597),(13155879981504,13168458965597)⟩,⟨(271371109872242,271585840424853),(272011534278237,272226925347939)⟩⟩
private theorem minor310Cell12Weight29Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (241634437/5000000000 : ℝ)≤minorWeight p (87511/100000 : ℝ) (145111/100000 : ℝ) (145111/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (87511/100000:ℚ))
    (RatInterval.point_contains (145111/100000:ℚ)) (RatInterval.point_contains (145111/100000:ℚ))
  have h0 : (((241634437/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight29Corner1.range
    (RatInterval.point (87511/100000:ℚ)) (RatInterval.point (145111/100000:ℚ))
    (RatInterval.point (145111/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight29Corner2 : MinorBoxPowers := ⟨⟨(32287368802517,32335490694603),(32287368802517,32335490694603)⟩,⟨(6567218440151,6570723792469),(6567218440151,6570723792469)⟩,⟨(32287368802517,32335490694603),(32287368802517,32335490694603)⟩,⟨(13155879981504,13168458965597),(13155879981504,13168458965597)⟩,⟨(271371109872242,271585840424853),(272011534278237,272226925347939)⟩⟩
private theorem minor310Cell12Weight29Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (241634437/5000000000 : ℝ)≤minorWeight p (145111/100000 : ℝ) (87511/100000 : ℝ) (145111/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (145111/100000:ℚ))
    (RatInterval.point_contains (87511/100000:ℚ)) (RatInterval.point_contains (145111/100000:ℚ))
  have h0 : (((241634437/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight29Corner2.range
    (RatInterval.point (145111/100000:ℚ)) (RatInterval.point (87511/100000:ℚ))
    (RatInterval.point (145111/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight29Corner3 : MinorBoxPowers := ⟨⟨(32287368802517,32335490694603),(32287368802517,32335490694603)⟩,⟨(32287368802517,32335490694603),(32287368802517,32335490694603)⟩,⟨(32287368802517,32335490694603),(32287368802517,32335490694603)⟩,⟨(23510613882167,23580747707307),(23510613882167,23580747707307)⟩,⟨(456083318260637,456500997050956),(457227482112888,457646483484022)⟩⟩
private theorem minor310Cell12Weight29Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (241634437/5000000000 : ℝ)≤minorWeight p (145111/100000 : ℝ) (145111/100000 : ℝ) (145111/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (145111/100000:ℚ))
    (RatInterval.point_contains (145111/100000:ℚ)) (RatInterval.point_contains (145111/100000:ℚ))
  have h0 : (((241634437/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight29Corner3.range
    (RatInterval.point (145111/100000:ℚ)) (RatInterval.point (145111/100000:ℚ))
    (RatInterval.point (145111/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight29 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(87511/100000:ℚ), (145111/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(87511/100000:ℚ), (145111/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(87511/100000:ℚ), (145111/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (241634437/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(87511/100000:ℚ), (145111/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight29Corner0Sound p hp) (minor310Cell12Weight29Corner1Sound p hp) (minor310Cell12Weight29Corner2Sound p hp) (minor310Cell12Weight29Corner3Sound p hp)


private def minor310Cell12Weight30Corner0 : MinorBoxPowers := ⟨⟨(3431201750947,3435862615614),(3431201750947,3435862615614)⟩,⟨(7049303471993,7052432127022),(7049303471993,7052432127022)⟩,⟨(13693184228621,13698654123103),(13693184228621,13698654123103)⟩,⟨(5952700006727,5963431560074),(5952700006727,5963431560074)⟩,⟨(44148137831191,44163849845821),(44188884142520,44204620430153)⟩⟩
private theorem minor310Cell12Weight30Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (1140975159/10000000000 : ℝ)≤minorWeight p (213667/300000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (213667/300000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1140975159/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight30Corner0.range
    (RatInterval.point (213667/300000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight30Corner1 : MinorBoxPowers := ⟨⟨(3431201750947,3435862615614),(3431201750947,3435862615614)⟩,⟨(13693184228621,13698654123103),(13693184228621,13698654123103)⟩,⟨(13693184228621,13698654123103),(13693184228621,13698654123103)⟩,⟨(7588696845773,7595970860192),(7588696845773,7595970860192)⟩,⟨(66423859904183,66454004339573),(66480439098413,66510622780059)⟩⟩
private theorem minor310Cell12Weight30Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (1140975159/10000000000 : ℝ)≤minorWeight p (213667/300000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (213667/300000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1140975159/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight30Corner1.range
    (RatInterval.point (213667/300000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight30Corner2 : MinorBoxPowers := ⟨⟨(8837650691386,8839036606600),(8837650691386,8839036606600)⟩,⟨(7049303471993,7052432127022),(7049303471993,7052432127022)⟩,⟨(13693184228621,13698654123103),(13693184228621,13698654123103)⟩,⟨(8411766373905,8416819437370),(8411766373905,8416819437370)⟩,⟨(61998550137232,62025661560247),(62033760409186,62060895672569)⟩⟩
private theorem minor310Cell12Weight30Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (1140975159/10000000000 : ℝ)≤minorWeight p (288467/300000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (288467/300000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1140975159/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight30Corner2.range
    (RatInterval.point (288467/300000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight30Corner3 : MinorBoxPowers := ⟨⟨(8837650691386,8839036606600),(8837650691386,8839036606600)⟩,⟨(13693184228621,13698654123103),(13693184228621,13698654123103)⟩,⟨(13693184228621,13698654123103),(13693184228621,13698654123103)⟩,⟨(10720994202363,10723595154620),(10720994202363,10723595154620)⟩,⟨(87180885579195,87226133423628),(87230797012980,87276082731485)⟩⟩
private theorem minor310Cell12Weight30Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (1140975159/10000000000 : ℝ)≤minorWeight p (288467/300000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (288467/300000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1140975159/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight30Corner3.range
    (RatInterval.point (288467/300000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight30 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(213667/300000:ℚ), (288467/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1140975159/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight30Corner0Sound p hp) (minor310Cell12Weight30Corner1Sound p hp) (minor310Cell12Weight30Corner2Sound p hp) (minor310Cell12Weight30Corner3Sound p hp)


private def minor310Cell12Weight31Corner0 : MinorBoxPowers := ⟨⟨(7049303471993,7052432127022),(7049303471993,7052432127022)⟩,⟨(7049303471993,7052432127022),(7049303471993,7052432127022)⟩,⟨(8837650691386,8839036606600),(8837650691386,8839036606600)⟩,⟨(7744622852896,7751498888327),(7744622852896,7751498888327)⟩,⟨(40412972642006,40426498993176),(40435631474130,40449170842168)⟩⟩
private theorem minor310Cell12Weight31Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (90062617/625000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (288467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (288467/300000:ℚ))
  have h0 : (((90062617/625000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (288467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight31Corner1 : MinorBoxPowers := ⟨⟨(7049303471993,7052432127022),(7049303471993,7052432127022)⟩,⟨(13693184228621,13698654123103),(13693184228621,13698654123103)⟩,⟨(8837650691386,8839036606600),(8837650691386,8839036606600)⟩,⟨(9873098753349,9873536584666),(9873098753349,9873536584666)⟩,⟨(61998550137232,62025661560247),(62033760409186,62060895672569)⟩⟩
private theorem minor310Cell12Weight31Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (90062617/625000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (288467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (288467/300000:ℚ))
  have h0 : (((90062617/625000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (288467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight31Corner2 : MinorBoxPowers := ⟨⟨(13693184228621,13698654123103),(13693184228621,13698654123103)⟩,⟨(7049303471993,7052432127022),(7049303471993,7052432127022)⟩,⟨(8837650691386,8839036606600),(8837650691386,8839036606600)⟩,⟨(9873098753349,9873536584666),(9873098753349,9873536584666)⟩,⟨(61998550137232,62025661560247),(62033760409186,62060895672569)⟩⟩
private theorem minor310Cell12Weight31Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (90062617/625000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (288467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (288467/300000:ℚ))
  have h0 : (((90062617/625000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (288467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight31Corner3 : MinorBoxPowers := ⟨⟨(13693184228621,13698654123103),(13693184228621,13698654123103)⟩,⟨(13693184228621,13698654123103),(13693184228621,13698654123103)⟩,⟨(8837650691386,8839036606600),(8837650691386,8839036606600)⟩,⟨(12576499860629,12586549512472),(12576499860629,12586549512472)⟩,⟨(87180885579195,87226133423628),(87230797012980,87276082731485)⟩⟩
private theorem minor310Cell12Weight31Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (90062617/625000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (288467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (288467/300000:ℚ))
  have h0 : (((90062617/625000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (288467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight31 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(213667/300000:ℚ), (288467/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (90062617/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(213667/300000:ℚ), (288467/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight31Corner0Sound p hp) (minor310Cell12Weight31Corner1Sound p hp) (minor310Cell12Weight31Corner2Sound p hp) (minor310Cell12Weight31Corner3Sound p hp)


private theorem minor310Cell12Weight32First (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (117833/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (117833/300000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (117833/300000 : ℝ)
  have h2 : (⟨(117833/300000:ℚ), (117833/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (117833/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (16489998751/312500000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (117833/300000:ℚ) (525711144627,527679960032)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(31257291711443/5000000000000:ℚ), (31330170474689/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62514583422886,62660340949378)) (right:=powerIntervalFromScaled (179/100:ℚ) (62514583422886,62660340949378)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(31257291711443/5000000000000:ℚ), (6318802090941/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(71766741769473/10000000000000:ℚ), (72792600087641/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(525711144627/10000000000000:ℚ), (16489998751/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (117833/300000:ℚ) (525711144627,527679960032)) (right:=powerIntervalFromScaled (117833/300000:ℚ) (525711144627,527679960032)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(272581228489/1250000000000:ℚ), (2190927194053/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(3478790728771/500000000000:ℚ), (70611950259729/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (3478790728771/500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell12Weight32Second (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((117833/300000 : ℝ)^p+(179/100 : ℝ)^p) (117833/300000 : ℝ) := by
  let v0 : ℝ := (117833/300000 : ℝ)
  have h0 : (⟨(117833/300000:ℚ), (117833/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (117833/300000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(525711144627/10000000000000:ℚ), (16489998751/312500000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (117833/300000:ℚ) (525711144627,527679960032)) (right:=powerIntervalFromScaled (117833/300000:ℚ) (525711144627,527679960032)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(31257291711443/5000000000000:ℚ), (31330170474689/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62514583422886,62660340949378)) (right:=powerIntervalFromScaled (179/100:ℚ) (62514583422886,62660340949378)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(63040294567513/10000000000000:ℚ), (6318802090941/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(4523141135219/625000000000:ℚ), (72792600087641/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(272581228489/1250000000000:ℚ), (2190927194053/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(70179330969451/10000000000000:ℚ), (70611950259729/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (70179330969451/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell12Weight32Data : MinorBoxPowers := ⟨⟨(525711144627,527679960032),(525711144627,527679960032)⟩,⟨(525711144627,527679960032),(525711144627,527679960032)⟩,⟨(62514583422886,62660340949378),(62514583422886,62660340949378)⟩,⟨(1161212352506,1169926239520),(1161212352506,1169926239520)⟩,⟨(224541078193143,224708553058159),(225431386830170,225599739654480)⟩⟩

private theorem minor310Cell12Weight32 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (117833/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (117833/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(26051497/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (117833/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (117833/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell12Weight32First p hp y hy)
  have boundY : minorWeight p (117833/300000 : ℝ) y (179/100 : ℝ)≤minorWeight p (117833/300000 : ℝ) (117833/300000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (117833/300000 : ℝ) y,minorWeight_swap p (117833/300000 : ℝ) (117833/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(117833/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell12Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell12Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (117833/300000:ℚ)) (RatInterval.point_contains (117833/300000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell12Weight32Data.range (RatInterval.point (117833/300000:ℚ)) (RatInterval.point (117833/300000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((26051497/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell12Weight33First (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (117833/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (117833/300000 : ℝ)
  have h2 : (⟨(117833/300000:ℚ), (117833/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (117833/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(31257291711443/5000000000000:ℚ), (121765553336039/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62514583422886,62660340949378)) (right:=powerIntervalFromScaled (221/100:ℚ) (121379928564699,121765553336039)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(31257291711443/5000000000000:ℚ), (121765553336041/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(71766741769473/10000000000000:ℚ), (1753423968039/125000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(525711144627/10000000000000:ℚ), (16489998751/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (117833/300000:ℚ) (525711144627,527679960032)) (right:=powerIntervalFromScaled (117833/300000:ℚ) (525711144627,527679960032)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(272581228489/1250000000000:ℚ), (2190927194053/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(3478790728771/500000000000:ℚ), (17261658451901/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (3478790728771/500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell12Weight33Second (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((117833/300000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (117833/300000 : ℝ)
  have h0 : (⟨(117833/300000:ℚ), (117833/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (117833/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(525711144627/10000000000000:ℚ), (16489998751/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (117833/300000:ℚ) (525711144627,527679960032)) (right:=powerIntervalFromScaled (117833/300000:ℚ) (525711144627,527679960032)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(525711144627/10000000000000:ℚ), (263839980017/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(603516394031/10000000000000:ℚ), (15197182849/250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(31257291711443/5000000000000:ℚ), (31330170474689/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62514583422886,62660340949378)) (right:=powerIntervalFromScaled (179/100:ℚ) (62514583422886,62660340949378)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(259310492038131/10000000000000:ℚ), (130082867810909/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-259562219227787/10000000000000:ℚ), (-258702604724171/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-258702604724171/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell12Weight33Data : MinorBoxPowers := ⟨⟨(525711144627,527679960032),(525711144627,527679960032)⟩,⟨(62514583422886,62660340949378),(62514583422886,62660340949378)⟩,⟨(0,2),(0,2)⟩,⟨(6664115495538,6673513146767),(6664115495538,6673513146767)⟩,⟨(221425754977924,221590164419132),(222299386072259,222464654096862)⟩⟩

private theorem minor310Cell12Weight33 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (117833/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (117833/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(301388299/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (117833/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell12Weight33First p hp y hy)
  have boundY : minorWeight p (117833/300000 : ℝ) y (0 : ℝ)≤minorWeight p (117833/300000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (117833/300000 : ℝ) y,minorWeight_swap p (117833/300000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(117833/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell12Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell12Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (117833/300000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell12Weight33Data.range (RatInterval.point (117833/300000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((301388299/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell12Weight34Corner0 : MinorBoxPowers := ⟨⟨(5525408214609,5529569459269),(5525408214609,5529569459269)⟩,⟨(5525408214609,5529569459269),(5525408214609,5529569459269)⟩,⟨(35670348031052,35728035311386),(35670348031052,35728035311386)⟩,⟨(6481529594036,6491295890215),(6481529594036,6491295890215)⟩,⟨(133766777233597,133849933964619),(134084878451592,134168309293613)⟩⟩
private theorem minor310Cell12Weight34Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (413029277/10000000000 : ℝ)≤minorWeight p (248533/300000 : ℝ) (248533/300000 : ℝ) (449333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (248533/300000:ℚ))
    (RatInterval.point_contains (248533/300000:ℚ)) (RatInterval.point_contains (449333/300000:ℚ))
  have h0 : (((413029277/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight34Corner0.range
    (RatInterval.point (248533/300000:ℚ)) (RatInterval.point (248533/300000:ℚ))
    (RatInterval.point (449333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight34Corner1 : MinorBoxPowers := ⟨⟨(5525408214609,5529569459269),(5525408214609,5529569459269)⟩,⟨(35670348031052,35728035311386),(35670348031052,35728035311386)⟩,⟨(35670348031052,35728035311386),(35670348031052,35728035311386)⟩,⟨(12810878977034,12821940816921),(12810878977034,12821940816921)⟩,⟨(309104568732994,309358807900336),(309913687244476,310168786208994)⟩⟩
private theorem minor310Cell12Weight34Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (413029277/10000000000 : ℝ)≤minorWeight p (248533/300000 : ℝ) (449333/300000 : ℝ) (449333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (248533/300000:ℚ))
    (RatInterval.point_contains (449333/300000:ℚ)) (RatInterval.point_contains (449333/300000:ℚ))
  have h0 : (((413029277/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight34Corner1.range
    (RatInterval.point (248533/300000:ℚ)) (RatInterval.point (449333/300000:ℚ))
    (RatInterval.point (449333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight34Corner2 : MinorBoxPowers := ⟨⟨(35670348031052,35728035311386),(35670348031052,35728035311386)⟩,⟨(5525408214609,5529569459269),(5525408214609,5529569459269)⟩,⟨(35670348031052,35728035311386),(35670348031052,35728035311386)⟩,⟨(12810878977034,12821940816921),(12810878977034,12821940816921)⟩,⟨(309104568732994,309358807900336),(309913687244476,310168786208994)⟩⟩
private theorem minor310Cell12Weight34Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (413029277/10000000000 : ℝ)≤minorWeight p (449333/300000 : ℝ) (248533/300000 : ℝ) (449333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (449333/300000:ℚ))
    (RatInterval.point_contains (248533/300000:ℚ)) (RatInterval.point_contains (449333/300000:ℚ))
  have h0 : (((413029277/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight34Corner2.range
    (RatInterval.point (449333/300000:ℚ)) (RatInterval.point (248533/300000:ℚ))
    (RatInterval.point (449333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight34Corner3 : MinorBoxPowers := ⟨⟨(35670348031052,35728035311386),(35670348031052,35728035311386)⟩,⟨(35670348031052,35728035311386),(35670348031052,35728035311386)⟩,⟨(35670348031052,35728035311386),(35670348031052,35728035311386)⟩,⟨(25282874627806,25364717375331),(25282874627806,25364717375331)⟩,⟨(539320398359379,539835989367877),(540788554791602,541305901976746)⟩⟩
private theorem minor310Cell12Weight34Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (413029277/10000000000 : ℝ)≤minorWeight p (449333/300000 : ℝ) (449333/300000 : ℝ) (449333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (449333/300000:ℚ))
    (RatInterval.point_contains (449333/300000:ℚ)) (RatInterval.point_contains (449333/300000:ℚ))
  have h0 : (((413029277/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight34Corner3.range
    (RatInterval.point (449333/300000:ℚ)) (RatInterval.point (449333/300000:ℚ))
    (RatInterval.point (449333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight34 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(248533/300000:ℚ), (449333/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(248533/300000:ℚ), (449333/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(248533/300000:ℚ), (449333/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (413029277/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(248533/300000:ℚ), (449333/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight34Corner0Sound p hp) (minor310Cell12Weight34Corner1Sound p hp) (minor310Cell12Weight34Corner2Sound p hp) (minor310Cell12Weight34Corner3Sound p hp)


private def minor310Cell12Weight35Corner0 : MinorBoxPowers := ⟨⟨(3184432849199,3189060550101),(3184432849199,3189060550101)⟩,⟨(6683583568101,6687001982089),(6683583568101,6687001982089)⟩,⟨(14286910870219,14293388805687),(14286910870219,14293388805687)⟩,⟨(5680820914134,5691986190452),(5680820914134,5691986190452)⟩,⟨(44090507567194,44106185266272),(44135117281237,44150821541290)⟩⟩
private theorem minor310Cell12Weight35Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (535965623/5000000000 : ℝ)≤minorWeight p (208667/300000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (208667/300000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((535965623/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight35Corner0.range
    (RatInterval.point (208667/300000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight35Corner1 : MinorBoxPowers := ⟨⟨(3184432849199,3189060550101),(3184432849199,3189060550101)⟩,⟨(14286910870219,14293388805687),(14286910870219,14293388805687)⟩,⟨(14286910870219,14293388805687),(14286910870219,14293388805687)⟩,⟨(7500085638017,7507580889561),(7500085638017,7507580889561)⟩,⟨(69870277558550,69902833333505),(69935371147756,69967972865168)⟩⟩
private theorem minor310Cell12Weight35Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (535965623/5000000000 : ℝ)≤minorWeight p (208667/300000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (208667/300000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((535965623/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight35Corner1.range
    (RatInterval.point (208667/300000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight35Corner2 : MinorBoxPowers := ⟨⟨(9329548610865,9330370292104),(9329548610865,9330370292104)⟩,⟨(6683583568101,6687001982089),(6683583568101,6687001982089)⟩,⟨(14286910870219,14293388805687),(14286910870219,14293388805687)⟩,⟨(8414506199711,8419551388484),(8414506199711,8419551388484)⟩,⟨(64558029076974,64586885809446),(64596451758677,64625334879424)⟩⟩
private theorem minor310Cell12Weight35Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (535965623/5000000000 : ℝ)≤minorWeight p (293467/300000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (293467/300000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((535965623/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight35Corner2.range
    (RatInterval.point (293467/300000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight35Corner3 : MinorBoxPowers := ⟨⟨(9329548610865,9330370292104),(9329548610865,9330370292104)⟩,⟨(14286910870219,14293388805687),(14286910870219,14293388805687)⟩,⟨(14286910870219,14293388805687),(14286910870219,14293388805687)⟩,⟨(11105168035874,11109224890801),(11105168035874,11109224890801)⟩,⟨(94087449731398,94138001916525),(94144992802605,94195589705197)⟩⟩
private theorem minor310Cell12Weight35Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (535965623/5000000000 : ℝ)≤minorWeight p (293467/300000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (293467/300000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((535965623/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight35Corner3.range
    (RatInterval.point (293467/300000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight35 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(208667/300000:ℚ), (293467/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (535965623/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight35Corner0Sound p hp) (minor310Cell12Weight35Corner1Sound p hp) (minor310Cell12Weight35Corner2Sound p hp) (minor310Cell12Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell12Weight36Corner0 : MinorBoxPowers := ⟨⟨(6683583568101,6687001982089),(6683583568101,6687001982089)⟩,⟨(6683583568101,6687001982089),(6683583568101,6687001982089)⟩,⟨(9329548610865,9330370292104),(9329548610865,9330370292104)⟩,⟨(7448830238040,7456451807207),(7448830238040,7456451807207)⟩,⟨(39705448868617,39718570308328),(39727990979140,39741125273224)⟩⟩
private theorem minor310Cell12Weight36Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (275425411/2000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (293467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (293467/300000:ℚ))
  have h0 : (((275425411/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (293467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight36Corner1 : MinorBoxPowers := ⟨⟨(6683583568101,6687001982089),(6683583568101,6687001982089)⟩,⟨(14286910870219,14293388805687),(14286910870219,14293388805687)⟩,⟨(9329548610865,9330370292104),(9329548610865,9330370292104)⟩,⟨(9834294291755,9834864881721),(9834294291755,9834864881721)⟩,⟨(64558029076974,64586885809446),(64596451758677,64625334879424)⟩⟩
private theorem minor310Cell12Weight36Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (275425411/2000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (293467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (293467/300000:ℚ))
  have h0 : (((275425411/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (293467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight36Corner2 : MinorBoxPowers := ⟨⟨(14286910870219,14293388805687),(14286910870219,14293388805687)⟩,⟨(6683583568101,6687001982089),(6683583568101,6687001982089)⟩,⟨(9329548610865,9330370292104),(9329548610865,9330370292104)⟩,⟨(9834294291755,9834864881721),(9834294291755,9834864881721)⟩,⟨(64558029076974,64586885809446),(64596451758677,64625334879424)⟩⟩
private theorem minor310Cell12Weight36Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (275425411/2000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (293467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (293467/300000:ℚ))
  have h0 : (((275425411/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (293467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight36Corner3 : MinorBoxPowers := ⟨⟨(14286910870219,14293388805687),(14286910870219,14293388805687)⟩,⟨(14286910870219,14293388805687),(14286910870219,14293388805687)⟩,⟨(9329548610865,9330370292104),(9329548610865,9330370292104)⟩,⟨(12971929510522,12983695577189),(12971929510522,12983695577189)⟩,⟨(94087449731398,94138001916525),(94144992802605,94195589705197)⟩⟩
private theorem minor310Cell12Weight36Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (275425411/2000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (293467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (293467/300000:ℚ))
  have h0 : (((275425411/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (293467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight36 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(208667/300000:ℚ), (293467/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (275425411/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(208667/300000:ℚ), (293467/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight36Corner0Sound p hp) (minor310Cell12Weight36Corner1Sound p hp) (minor310Cell12Weight36Corner2Sound p hp) (minor310Cell12Weight36Corner3Sound p hp)


private theorem minor310Cell12Weight37First (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (127333/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (127333/300000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (127333/300000 : ℝ)
  have h2 : (⟨(127333/300000:ℚ), (127333/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (127333/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (673560278407/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (127333/300000:ℚ) (671255329183,673560278407)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(740941450639/125000000000:ℚ), (59409504329717/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59275316051120,59409504329717)) (right:=powerIntervalFromScaled (44/25:ℚ) (59275316051120,59409504329717)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(740941450639/125000000000:ℚ), (15020766152031/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(13609612565337/2000000000000:ℚ), (69215690428559/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(671255329183/10000000000000:ℚ), (673560278407/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (127333/300000:ℚ) (671255329183,673560278407)) (right:=powerIntervalFromScaled (127333/300000:ℚ) (671255329183,673560278407)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2784367105451/10000000000000:ℚ), (1398311137973/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(65251440550739/10000000000000:ℚ), (16607830830777/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (65251440550739/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell12Weight37Second (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((127333/300000 : ℝ)^p+(44/25 : ℝ)^p) (127333/300000 : ℝ) := by
  let v0 : ℝ := (127333/300000 : ℝ)
  have h0 : (⟨(127333/300000:ℚ), (127333/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (127333/300000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(671255329183/10000000000000:ℚ), (673560278407/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (127333/300000:ℚ) (671255329183,673560278407)) (right:=powerIntervalFromScaled (127333/300000:ℚ) (671255329183,673560278407)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(740941450639/125000000000:ℚ), (59409504329717/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59275316051120,59409504329717)) (right:=powerIntervalFromScaled (44/25:ℚ) (59275316051120,59409504329717)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(59946571380303/10000000000000:ℚ), (15020766152031/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(68818663944587/10000000000000:ℚ), (69215690428559/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2784367105451/10000000000000:ℚ), (1398311137973/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(66022041668641/10000000000000:ℚ), (16607830830777/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (66022041668641/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell12Weight37Data : MinorBoxPowers := ⟨⟨(671255329183,673560278407),(671255329183,673560278407)⟩,⟨(671255329183,673560278407),(671255329183,673560278407)⟩,⟨(59275316051120,59409504329717),(59275316051120,59409504329717)⟩,⟨(1388342527117,1397893447763),(1388342527117,1397893447763)⟩,⟨(207299531971684,207450175634116),(208098692497018,208250108910121)⟩⟩

private theorem minor310Cell12Weight37 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (127333/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (127333/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(16858377/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (127333/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (127333/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell12Weight37First p hp y hy)
  have boundY : minorWeight p (127333/300000 : ℝ) y (44/25 : ℝ)≤minorWeight p (127333/300000 : ℝ) (127333/300000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (127333/300000 : ℝ) y,minorWeight_swap p (127333/300000 : ℝ) (127333/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(127333/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell12Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell12Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (127333/300000:ℚ)) (RatInterval.point_contains (127333/300000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell12Weight37Data.range (RatInterval.point (127333/300000:ℚ)) (RatInterval.point (127333/300000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((16858377/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell12Weight38First (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (127333/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (127333/300000 : ℝ)
  have h2 : (⟨(127333/300000:ℚ), (127333/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (127333/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(740941450639/125000000000:ℚ), (12705207251247/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59275316051120,59409504329717)) (right:=powerIntervalFromScaled (56/25:ℚ) (126642875162141,127052072512470)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(740941450639/125000000000:ℚ), (15881509064059/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(13609612565337/2000000000000:ℚ), (4573874610449/312500000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(671255329183/10000000000000:ℚ), (673560278407/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (127333/300000:ℚ) (671255329183,673560278407)) (right:=powerIntervalFromScaled (127333/300000:ℚ) (671255329183,673560278407)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2784367105451/10000000000000:ℚ), (1398311137973/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(65251440550739/10000000000000:ℚ), (143579620428917/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (65251440550739/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell12Weight38Second (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((127333/300000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (127333/300000 : ℝ)
  have h0 : (⟨(127333/300000:ℚ), (127333/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (127333/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(671255329183/10000000000000:ℚ), (673560278407/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (127333/300000:ℚ) (671255329183,673560278407)) (right:=powerIntervalFromScaled (127333/300000:ℚ) (671255329183,673560278407)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(671255329183/10000000000000:ℚ), (673560278409/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(385300558951/5000000000000:ℚ), (96992680091/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(740941450639/125000000000:ℚ), (59409504329717/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59275316051120,59409504329717)) (right:=powerIntervalFromScaled (44/25:ℚ) (59275316051120,59409504329717)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(49174802196009/2000000000000:ℚ), (49333652395397/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-245897660859083/10000000000000:ℚ), (-245098069539317/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-245098069539317/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell12Weight38Data : MinorBoxPowers := ⟨⟨(671255329183,673560278407),(671255329183,673560278407)⟩,⟨(59275316051120,59409504329717),(59275316051120,59409504329717)⟩,⟨(0,2),(0,2)⟩,⟨(7146261544618,7154603609097),(7146261544618,7154603609097)⟩,⟨(203452257523801,203599191445482),(204232194794807,204379879372705)⟩⟩

private theorem minor310Cell12Weight38 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (127333/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (127333/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(14066403/400000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (127333/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell12Weight38First p hp y hy)
  have boundY : minorWeight p (127333/300000 : ℝ) y (0 : ℝ)≤minorWeight p (127333/300000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (127333/300000 : ℝ) y,minorWeight_swap p (127333/300000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(127333/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell12Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell12Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (127333/300000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell12Weight38Data.range (RatInterval.point (127333/300000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((14066403/400000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell12Weight39Corner0 : MinorBoxPowers := ⟨⟨(4602530586451,4607065136315),(4602530586451,4607065136315)⟩,⟨(4602530586451,4607065136315),(4602530586451,4607065136315)⟩,⟨(39287481354827,39355848114107),(39287481354827,39355848114107)⟩,⟨(5671037906848,5682217961632),(5671037906848,5682217961632)⟩,⟨(142408865876643,142499532674082),(142791650024935,142882652432781)⟩⟩
private theorem minor310Cell12Weight39Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (350426869/10000000000 : ℝ)≤minorWeight p (234533/300000 : ℝ) (234533/300000 : ℝ) (463333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (234533/300000:ℚ))
    (RatInterval.point_contains (234533/300000:ℚ)) (RatInterval.point_contains (463333/300000:ℚ))
  have h0 : (((350426869/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight39Corner0.range
    (RatInterval.point (234533/300000:ℚ)) (RatInterval.point (234533/300000:ℚ))
    (RatInterval.point (463333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight39Corner1 : MinorBoxPowers := ⟨⟨(4602530586451,4607065136315),(4602530586451,4607065136315)⟩,⟨(39287481354827,39355848114107),(39287481354827,39355848114107)⟩,⟨(39287481354827,39355848114107),(39287481354827,39355848114107)⟩,⟨(12415641830996,12425005630443),(12415641830996,12425005630443)⟩,⟨(352988663257310,353290235617704),(353997831832686,354300508737050)⟩⟩
private theorem minor310Cell12Weight39Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (350426869/10000000000 : ℝ)≤minorWeight p (234533/300000 : ℝ) (463333/300000 : ℝ) (463333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (234533/300000:ℚ))
    (RatInterval.point_contains (463333/300000:ℚ)) (RatInterval.point_contains (463333/300000:ℚ))
  have h0 : (((350426869/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight39Corner1.range
    (RatInterval.point (234533/300000:ℚ)) (RatInterval.point (463333/300000:ℚ))
    (RatInterval.point (463333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight39Corner2 : MinorBoxPowers := ⟨⟨(39287481354827,39355848114107),(39287481354827,39355848114107)⟩,⟨(4602530586451,4607065136315),(4602530586451,4607065136315)⟩,⟨(39287481354827,39355848114107),(39287481354827,39355848114107)⟩,⟨(12415641830996,12425005630443),(12415641830996,12425005630443)⟩,⟨(352988663257310,353290235617704),(353997831832686,354300508737050)⟩⟩
private theorem minor310Cell12Weight39Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (350426869/10000000000 : ℝ)≤minorWeight p (463333/300000 : ℝ) (234533/300000 : ℝ) (463333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (463333/300000:ℚ))
    (RatInterval.point_contains (234533/300000:ℚ)) (RatInterval.point_contains (463333/300000:ℚ))
  have h0 : (((350426869/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight39Corner2.range
    (RatInterval.point (463333/300000:ℚ)) (RatInterval.point (234533/300000:ℚ))
    (RatInterval.point (463333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight39Corner3 : MinorBoxPowers := ⟨⟨(39287481354827,39355848114107),(39287481354827,39355848114107)⟩,⟨(39287481354827,39355848114107),(39287481354827,39355848114107)⟩,⟨(39287481354827,39355848114107),(39287481354827,39355848114107)⟩,⟨(27128167753595,27222664960510),(27128167753595,27222664960510)⟩,⟨(634476602403153,635107891099391),(636335165812772,636968750181471)⟩⟩
private theorem minor310Cell12Weight39Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (350426869/10000000000 : ℝ)≤minorWeight p (463333/300000 : ℝ) (463333/300000 : ℝ) (463333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (463333/300000:ℚ))
    (RatInterval.point_contains (463333/300000:ℚ)) (RatInterval.point_contains (463333/300000:ℚ))
  have h0 : (((350426869/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight39Corner3.range
    (RatInterval.point (463333/300000:ℚ)) (RatInterval.point (463333/300000:ℚ))
    (RatInterval.point (463333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight39 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(234533/300000:ℚ), (463333/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(234533/300000:ℚ), (463333/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(234533/300000:ℚ), (463333/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (350426869/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(234533/300000:ℚ), (463333/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight39Corner0Sound p hp) (minor310Cell12Weight39Corner1Sound p hp) (minor310Cell12Weight39Corner2Sound p hp) (minor310Cell12Weight39Corner3Sound p hp)


private def minor310Cell12Weight40Corner0 : MinorBoxPowers := ⟨⟨(2950066088718,2954639827750),(2950066088718,2954639827750)⟩,⟨(6331035820452,6334709539351),(6331035820452,6334709539351)⟩,⟨(14897965770068,14905513957200),(14897965770068,14905513957200)⟩,⟨(5415960371436,5427504795896),(5415960371436,5427504795896)⟩,⟨(44164663340378,44180385198340),(44213212617705,44228963402360)⟩⟩
private theorem minor310Cell12Weight40Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (62827733/625000000 : ℝ)≤minorWeight p (67889/100000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (67889/100000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((62827733/625000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight40Corner0.range
    (RatInterval.point (67889/100000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight40Corner1 : MinorBoxPowers := ⟨⟨(2950066088718,2954639827750),(2950066088718,2954639827750)⟩,⟨(14897965770068,14905513957200),(14897965770068,14905513957200)⟩,⟨(14897965770068,14905513957200),(14897965770068,14905513957200)⟩,⟨(7406075833576,7413801835736),(7406075833576,7413801835736)⟩,⟨(73564833396097,73600019362437),(73639190271482,73674429637658)⟩⟩
private theorem minor310Cell12Weight40Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (62827733/625000000 : ℝ)≤minorWeight p (67889/100000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (67889/100000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((62827733/625000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight40Corner1.range
    (RatInterval.point (67889/100000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight40Corner2 : MinorBoxPowers := ⟨⟨(9839816668016,9840018311571),(9839816668016,9840018311571)⟩,⟨(6331035820452,6334709539351),(6331035820452,6334709539351)⟩,⟨(14897965770068,14905513957200),(14897965770068,14905513957200)⟩,⟨(8411615864247,8416669360212),(8411615864247,8416669360212)⟩,⟨(67337440632350,67368220180963),(67379098848451,67409907428647)⟩⟩
private theorem minor310Cell12Weight40Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (62827733/625000000 : ℝ)≤minorWeight p (99489/100000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (99489/100000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((62827733/625000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight40Corner2.range
    (RatInterval.point (99489/100000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight40Corner3 : MinorBoxPowers := ⟨⟨(9839816668016,9840018311571),(9839816668016,9840018311571)⟩,⟨(14897965770068,14905513957200),(14897965770068,14905513957200)⟩,⟨(14897965770068,14905513957200),(14897965770068,14905513957200)⟩,⟨(11496907160854,11502496455125),(11496907160854,11502496455125)⟩,⟨(101434241307524,101490569303063),(101500113652042,101556494025832)⟩⟩
private theorem minor310Cell12Weight40Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (62827733/625000000 : ℝ)≤minorWeight p (99489/100000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (99489/100000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((62827733/625000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight40Corner3.range
    (RatInterval.point (99489/100000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight40 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(67889/100000:ℚ), (99489/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (62827733/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight40Corner0Sound p hp) (minor310Cell12Weight40Corner1Sound p hp) (minor310Cell12Weight40Corner2Sound p hp) (minor310Cell12Weight40Corner3Sound p hp)


private def minor310Cell12Weight41Corner0 : MinorBoxPowers := ⟨⟨(6331035820452,6334709539351),(6331035820452,6334709539351)⟩,⟨(6331035820452,6334709539351),(6331035820452,6334709539351)⟩,⟨(9839816668016,9840018311571),(9839816668016,9840018311571)⟩,⟨(7159539864623,7167851227512),(7159539864623,7167851227512)⟩,⟨(39133739155877,39146535615352),(39155828836829,39168637815864)⟩⟩
private theorem minor310Cell12Weight41Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (52677213/400000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (99489/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (99489/100000:ℚ))
  have h0 : (((52677213/400000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (99489/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight41Corner1 : MinorBoxPowers := ⟨⟨(6331035820452,6334709539351),(6331035820452,6334709539351)⟩,⟨(14897965770068,14905513957200),(14897965770068,14905513957200)⟩,⟨(9839816668016,9840018311571),(9839816668016,9840018311571)⟩,⟨(9790340315369,9791060641530),(9790340315369,9791060641530)⟩,⟨(67337440632350,67368220180963),(67379098848451,67409907428647)⟩⟩
private theorem minor310Cell12Weight41Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (52677213/400000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (99489/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (99489/100000:ℚ))
  have h0 : (((52677213/400000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (99489/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight41Corner2 : MinorBoxPowers := ⟨⟨(14897965770068,14905513957200),(14897965770068,14905513957200)⟩,⟨(6331035820452,6334709539351),(6331035820452,6334709539351)⟩,⟨(9839816668016,9840018311571),(9839816668016,9840018311571)⟩,⟨(9790340315369,9791060641530),(9790340315369,9791060641530)⟩,⟨(67337440632350,67368220180963),(67379098848451,67409907428647)⟩⟩
private theorem minor310Cell12Weight41Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (52677213/400000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (99489/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (99489/100000:ℚ))
  have h0 : (((52677213/400000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (99489/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight41Corner3 : MinorBoxPowers := ⟨⟨(14897965770068,14905513957200),(14897965770068,14905513957200)⟩,⟨(14897965770068,14905513957200),(14897965770068,14905513957200)⟩,⟨(9839816668016,9840018311571),(9839816668016,9840018311571)⟩,⟨(13374282674583,13387838506826),(13374282674583,13387838506826)⟩,⟨(101434241307524,101490569303063),(101500113652042,101556494025832)⟩⟩
private theorem minor310Cell12Weight41Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (52677213/400000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (99489/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (99489/100000:ℚ))
  have h0 : (((52677213/400000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (99489/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight41 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(67889/100000:ℚ), (99489/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (52677213/400000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(67889/100000:ℚ), (99489/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight41Corner0Sound p hp) (minor310Cell12Weight41Corner1Sound p hp) (minor310Cell12Weight41Corner2Sound p hp) (minor310Cell12Weight41Corner3Sound p hp)


private theorem minor310Cell12Weight42First (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (45611/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (45611/100000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (45611/100000 : ℝ)
  have h2 : (⟨(45611/100000:ℚ), (45611/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (45611/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (42239725421/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (45611/100000:ℚ) (842145942321,844794508420)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(28076252335711/5000000000000:ℚ), (56275753292277/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56152504671422,56275753292277)) (right:=powerIntervalFromScaled (173/100:ℚ) (56152504671422,56275753292277)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(28076252335711/5000000000000:ℚ), (57120547800697/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8057884420349/1250000000000:ℚ), (65802871066403/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(842145942321/10000000000000:ℚ), (42239725421/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45611/100000:ℚ) (842145942321,844794508420)) (right:=powerIntervalFromScaled (45611/100000:ℚ) (842145942321,844794508420)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3493221368747/10000000000000:ℚ), (43844834987/125000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(7619436070479/1250000000000:ℚ), (7788706212207/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (7619436070479/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell12Weight42Second (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((45611/100000 : ℝ)^p+(173/100 : ℝ)^p) (45611/100000 : ℝ) := by
  let v0 : ℝ := (45611/100000 : ℝ)
  have h0 : (⟨(45611/100000:ℚ), (45611/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (45611/100000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(842145942321/10000000000000:ℚ), (42239725421/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45611/100000:ℚ) (842145942321,844794508420)) (right:=powerIntervalFromScaled (45611/100000:ℚ) (842145942321,844794508420)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(28076252335711/5000000000000:ℚ), (56275753292277/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56152504671422,56275753292277)) (right:=powerIntervalFromScaled (173/100:ℚ) (56152504671422,56275753292277)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(56994650613743/10000000000000:ℚ), (57120547800697/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(127792693173/19531250000:ℚ), (65802871066403/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(3493221368747/10000000000000:ℚ), (43844834987/125000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(3870142006601/625000000000:ℚ), (7788706212207/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (3870142006601/625000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell12Weight42Data : MinorBoxPowers := ⟨⟨(842145942321,844794508420),(842145942321,844794508420)⟩,⟨(842145942321,844794508420),(842145942321,844794508420)⟩,⟨(56152504671422,56275753292277),(56152504671422,56275753292277)⟩,⟨(1638688268946,1649011893251),(1638688268946,1649011893251)⟩,⟨(191551313675608,191686884075714),(192268085622640,192404335514721)⟩⟩

private theorem minor310Cell12Weight42 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (45611/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (45611/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(17217443/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (45611/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (45611/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell12Weight42First p hp y hy)
  have boundY : minorWeight p (45611/100000 : ℝ) y (173/100 : ℝ)≤minorWeight p (45611/100000 : ℝ) (45611/100000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (45611/100000 : ℝ) y,minorWeight_swap p (45611/100000 : ℝ) (45611/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(45611/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell12Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell12Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (45611/100000:ℚ)) (RatInterval.point_contains (45611/100000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell12Weight42Data.range (RatInterval.point (45611/100000:ℚ)) (RatInterval.point (45611/100000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((17217443/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell12Weight43First (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (45611/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (45611/100000 : ℝ)
  have h2 : (⟨(45611/100000:ℚ), (45611/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (45611/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(28076252335711/5000000000000:ℚ), (132493173303467/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56152504671422,56275753292277)) (right:=powerIntervalFromScaled (227/100:ℚ) (132059423924972,132493173303467)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(28076252335711/5000000000000:ℚ), (132493173303469/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8057884420349/1250000000000:ℚ), (152632135645597/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(842145942321/10000000000000:ℚ), (42239725421/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45611/100000:ℚ) (842145942321,844794508420)) (right:=powerIntervalFromScaled (45611/100000:ℚ) (842145942321,844794508420)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3493221368747/10000000000000:ℚ), (43844834987/125000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(7619436070479/1250000000000:ℚ), (2982778285537/200000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (7619436070479/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell12Weight43Second (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((45611/100000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (45611/100000 : ℝ)
  have h0 : (⟨(45611/100000:ℚ), (45611/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (45611/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(842145942321/10000000000000:ℚ), (42239725421/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45611/100000:ℚ) (842145942321,844794508420)) (right:=powerIntervalFromScaled (45611/100000:ℚ) (842145942321,844794508420)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(842145942321/10000000000000:ℚ), (422397254211/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(120847942723/1250000000000:ℚ), (973203273703/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(28076252335711/5000000000000:ℚ), (56275753292277/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56152504671422,56275753292277)) (right:=powerIntervalFromScaled (173/100:ℚ) (56152504671422,56275753292277)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(116460294688529/5000000000000:ℚ), (46731385533907/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-232690144127751/10000000000000:ℚ), (-46389477220671/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-46389477220671/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell12Weight43Data : MinorBoxPowers := ⟨⟨(842145942321,844794508420),(842145942321,844794508420)⟩,⟨(56152504671422,56275753292277),(56152504671422,56275753292277)⟩,⟨(0,2),(0,2)⟩,⟨(7611623234815,7618839423281),(7611623234815,7618839423281)⟩,⟨(186882405307873,187013565486125),(187577414728153,187709229652401)⟩⟩

private theorem minor310Cell12Weight43 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (45611/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (45611/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(203840469/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (45611/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell12Weight43First p hp y hy)
  have boundY : minorWeight p (45611/100000 : ℝ) y (0 : ℝ)≤minorWeight p (45611/100000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (45611/100000 : ℝ) y,minorWeight_swap p (45611/100000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(45611/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell12Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell12Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (45611/100000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell12Weight43Data.range (RatInterval.point (45611/100000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((203840469/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell12Weight44Corner0 : MinorBoxPowers := ⟨⟨(3790901902404,3795571150376),(3790901902404,3795571150376)⟩,⟨(3790901902404,3795571150376),(3790901902404,3795571150376)⟩,⟨(43147163075246,43227393248345),(43147163075246,43227393248345)⟩,⟨(4921253876254,4933384343668),(4921253876254,4933384343668)⟩,⟨(153631047985886,153731653712464),(154087666830702,154188681225359)⟩⟩
private theorem minor310Cell12Weight44Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (73839903/2500000000 : ℝ)≤minorWeight p (73511/100000 : ℝ) (73511/100000 : ℝ) (159111/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (73511/100000:ℚ))
    (RatInterval.point_contains (73511/100000:ℚ)) (RatInterval.point_contains (159111/100000:ℚ))
  have h0 : (((73839903/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight44Corner0.range
    (RatInterval.point (73511/100000:ℚ)) (RatInterval.point (73511/100000:ℚ))
    (RatInterval.point (159111/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight44Corner1 : MinorBoxPowers := ⟨⟨(3790901902404,3795571150376),(3790901902404,3795571150376)⟩,⟨(43147163075246,43227393248345),(43147163075246,43227393248345)⟩,⟨(43147163075246,43227393248345),(43147163075246,43227393248345)⟩,⟨(11970831320212,11978336833828),(11970831320212,11978336833828)⟩,⟨(403691858742953,404049743318747),(404937537432095,405296825554891)⟩⟩
private theorem minor310Cell12Weight44Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (73839903/2500000000 : ℝ)≤minorWeight p (73511/100000 : ℝ) (159111/100000 : ℝ) (159111/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (73511/100000:ℚ))
    (RatInterval.point_contains (159111/100000:ℚ)) (RatInterval.point_contains (159111/100000:ℚ))
  have h0 : (((73839903/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight44Corner1.range
    (RatInterval.point (73511/100000:ℚ)) (RatInterval.point (159111/100000:ℚ))
    (RatInterval.point (159111/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight44Corner2 : MinorBoxPowers := ⟨⟨(43147163075246,43227393248345),(43147163075246,43227393248345)⟩,⟨(3790901902404,3795571150376),(3790901902404,3795571150376)⟩,⟨(43147163075246,43227393248345),(43147163075246,43227393248345)⟩,⟨(11970831320212,11978336833828),(11970831320212,11978336833828)⟩,⟨(403691858742953,404049743318747),(404937537432095,405296825554891)⟩⟩
private theorem minor310Cell12Weight44Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (73839903/2500000000 : ℝ)≤minorWeight p (159111/100000 : ℝ) (73511/100000 : ℝ) (159111/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (159111/100000:ℚ))
    (RatInterval.point_contains (73511/100000:ℚ)) (RatInterval.point_contains (159111/100000:ℚ))
  have h0 : (((73839903/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight44Corner2.range
    (RatInterval.point (159111/100000:ℚ)) (RatInterval.point (73511/100000:ℚ))
    (RatInterval.point (159111/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight44Corner3 : MinorBoxPowers := ⟨⟨(43147163075246,43227393248345),(43147163075246,43227393248345)⟩,⟨(43147163075246,43227393248345),(43147163075246,43227393248345)⟩,⟨(43147163075246,43227393248345),(43147163075246,43227393248345)⟩,⟨(29047159619940,29155283777757),(29047159619940,29155283777757)⟩,⟨(742819850266542,743587027862986),(745145035768384,745915173407426)⟩⟩
private theorem minor310Cell12Weight44Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (73839903/2500000000 : ℝ)≤minorWeight p (159111/100000 : ℝ) (159111/100000 : ℝ) (159111/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (159111/100000:ℚ))
    (RatInterval.point_contains (159111/100000:ℚ)) (RatInterval.point_contains (159111/100000:ℚ))
  have h0 : (((73839903/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight44Corner3.range
    (RatInterval.point (159111/100000:ℚ)) (RatInterval.point (159111/100000:ℚ))
    (RatInterval.point (159111/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight44 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(73511/100000:ℚ), (159111/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(73511/100000:ℚ), (159111/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(73511/100000:ℚ), (159111/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (73839903/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(73511/100000:ℚ), (159111/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight44Corner0Sound p hp) (minor310Cell12Weight44Corner1Sound p hp) (minor310Cell12Weight44Corner2Sound p hp) (minor310Cell12Weight44Corner3Sound p hp)


private def minor310Cell12Weight45Corner0 : MinorBoxPowers := ⟨⟨(2727759756138,2732260476208),(2727759756138,2732260476208)⟩,⟨(5991401914414,5995298045571),(5991401914414,5995298045571)⟩,⟨(15526615612010,15535298158592),(15526615612010,15535298158592)⟩,⟨(5158076301554,5169946734168),(5158076301554,5169946734168)⟩,⟨(44369848272576,44385692471162),(44422442973779,44438318568402)⟩⟩
private theorem minor310Cell12Weight45Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (117635781/1250000000 : ℝ)≤minorWeight p (198667/300000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (198667/300000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((117635781/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight45Corner0.range
    (RatInterval.point (198667/300000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight45Corner1 : MinorBoxPowers := ⟨⟨(2727759756138,2732260476208),(2727759756138,2732260476208)⟩,⟨(15526615612010,15535298158592),(15526615612010,15535298158592)⟩,⟨(15526615612010,15535298158592),(15526615612010,15535298158592)⟩,⟨(7306696559706,7314661996556),(7306696559706,7314661996556)⟩,⟨(77518549880384,77556599785531),(77602982065768,77641093667093)⟩⟩
private theorem minor310Cell12Weight45Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (117635781/1250000000 : ℝ)≤minorWeight p (198667/300000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (198667/300000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((117635781/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight45Corner1.range
    (RatInterval.point (198667/300000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight45Corner2 : MinorBoxPowers := ⟨⟨(10368339326897,10368815883253),(10368339326897,10368815883253)⟩,⟨(5991401914414,5995298045571),(5991401914414,5995298045571)⟩,⟨(15526615612010,15535298158592),(15526615612010,15535298158592)⟩,⟨(8403096133378,8408174096122),(8403096133378,8408174096122)⟩,⟨(70345069013208,70377960224543),(70393529450833,70426454942387)⟩⟩
private theorem minor310Cell12Weight45Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (117635781/1250000000 : ℝ)≤minorWeight p (303467/300000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (303467/300000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((117635781/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight45Corner2.range
    (RatInterval.point (303467/300000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight45Corner3 : MinorBoxPowers := ⟨⟨(10368339326897,10368815883253),(10368339326897,10368815883253)⟩,⟨(15526615612010,15535298158592),(15526615612010,15535298158592)⟩,⟨(15526615612010,15535298158592),(15526615612010,15535298158592)⟩,⟨(11896244716573,11903444233687),(11896244716573,11903444233687)⟩,⟨(109240503866934,109303108642771),(109319675427004,109382344564329)⟩⟩
private theorem minor310Cell12Weight45Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (117635781/1250000000 : ℝ)≤minorWeight p (303467/300000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (303467/300000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((117635781/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight45Corner3.range
    (RatInterval.point (303467/300000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight45 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(198667/300000:ℚ), (303467/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (117635781/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight45Corner0Sound p hp) (minor310Cell12Weight45Corner1Sound p hp) (minor310Cell12Weight45Corner2Sound p hp) (minor310Cell12Weight45Corner3Sound p hp)


private def minor310Cell12Weight46Corner0 : MinorBoxPowers := ⟨⟨(5991401914414,5995298045571),(5991401914414,5995298045571)⟩,⟨(5991401914414,5995298045571),(5991401914414,5995298045571)⟩,⟨(10368339326897,10368815883253),(10368339326897,10368815883253)⟩,⟨(6876717836243,6885664425516),(6876717836243,6885664425516)⟩,⟨(38693696741394,38706244427370),(38717782038812,38730343310250)⟩⟩
private theorem minor310Cell12Weight46Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (63006451/500000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (303467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (303467/300000:ℚ))
  have h0 : (((63006451/500000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (303467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight46Corner1 : MinorBoxPowers := ⟨⟨(5991401914414,5995298045571),(5991401914414,5995298045571)⟩,⟨(15526615612010,15535298158592),(15526615612010,15535298158592)⟩,⟨(10368339326897,10368815883253),(10368339326897,10368815883253)⟩,⟨(9741246080638,9742132846647),(9741246080638,9742132846647)⟩,⟨(70345069013208,70377960224543),(70393529450833,70426454942387)⟩⟩
private theorem minor310Cell12Weight46Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (63006451/500000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (303467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (303467/300000:ℚ))
  have h0 : (((63006451/500000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (303467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight46Corner2 : MinorBoxPowers := ⟨⟨(15526615612010,15535298158592),(15526615612010,15535298158592)⟩,⟨(5991401914414,5995298045571),(5991401914414,5995298045571)⟩,⟨(10368339326897,10368815883253),(10368339326897,10368815883253)⟩,⟨(9741246080638,9742132846647),(9741246080638,9742132846647)⟩,⟨(70345069013208,70377960224543),(70393529450833,70426454942387)⟩⟩
private theorem minor310Cell12Weight46Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (63006451/500000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (303467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (303467/300000:ℚ))
  have h0 : (((63006451/500000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (303467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight46Corner3 : MinorBoxPowers := ⟨⟨(15526615612010,15535298158592),(15526615612010,15535298158592)⟩,⟨(15526615612010,15535298158592),(15526615612010,15535298158592)⟩,⟨(10368339326897,10368815883253),(10368339326897,10368815883253)⟩,⟨(13783586671753,13799006657427),(13783586671753,13799006657427)⟩,⟨(109240503866934,109303108642771),(109319675427004,109382344564329)⟩⟩
private theorem minor310Cell12Weight46Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (63006451/500000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (303467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (303467/300000:ℚ))
  have h0 : (((63006451/500000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (303467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight46 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(198667/300000:ℚ), (303467/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (63006451/500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(198667/300000:ℚ), (303467/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight46Corner0Sound p hp) (minor310Cell12Weight46Corner1Sound p hp) (minor310Cell12Weight46Corner2Sound p hp) (minor310Cell12Weight46Corner3Sound p hp)


private theorem minor310Cell12Weight47First (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (146333/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (146333/300000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (146333/300000 : ℝ)
  have h2 : (⟨(146333/300000:ℚ), (146333/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (146333/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1043565650763/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (146333/300000:ℚ) (1040573256061,1043565650763)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(53143873356659/10000000000000:ℚ), (1664274740997/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53143873356659,53256791711904)) (right:=powerIntervalFromScaled (17/10:ℚ) (53143873356659,53256791711904)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(53143873356659/10000000000000:ℚ), (54300357362667/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(15252291653361/2500000000000:ℚ), (62554011681793/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1040573256061/10000000000000:ℚ), (1043565650763/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (146333/300000:ℚ) (1040573256061,1043565650763)) (right:=powerIntervalFromScaled (146333/300000:ℚ) (1040573256061,1043565650763)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(4316297866141/10000000000000:ℚ), (270805286373/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14169070507869/2500000000000:ℚ), (14559428453913/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14169070507869/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell12Weight47Second (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((146333/300000 : ℝ)^p+(17/10 : ℝ)^p) (146333/300000 : ℝ) := by
  let v0 : ℝ := (146333/300000 : ℝ)
  have h0 : (⟨(146333/300000:ℚ), (146333/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (146333/300000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1040573256061/10000000000000:ℚ), (1043565650763/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (146333/300000:ℚ) (1040573256061,1043565650763)) (right:=powerIntervalFromScaled (146333/300000:ℚ) (1040573256061,1043565650763)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(53143873356659/10000000000000:ℚ), (1664274740997/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53143873356659,53256791711904)) (right:=powerIntervalFromScaled (17/10:ℚ) (53143873356659,53256791711904)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(677305582659/125000000000:ℚ), (54300357362667/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(31101872355701/5000000000000:ℚ), (62554011681793/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(4316297866141/10000000000000:ℚ), (270805286373/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(28935430064717/5000000000000:ℚ), (14559428453913/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (28935430064717/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell12Weight47Data : MinorBoxPowers := ⟨⟨(1040573256061,1043565650763),(1040573256061,1043565650763)⟩,⟨(1040573256061,1043565650763),(1040573256061,1043565650763)⟩,⟨(53143873356659,53256791711904),(53143873356659,53256791711904)⟩,⟨(1912763313918,1923780265784),(1912763313918,1923780265784)⟩,⟨(177224348198345,177346475049536),(177866759134753,177989482997427)⟩⟩

private theorem minor310Cell12Weight47 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (146333/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (146333/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(108550563/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (146333/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (146333/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell12Weight47First p hp y hy)
  have boundY : minorWeight p (146333/300000 : ℝ) y (17/10 : ℝ)≤minorWeight p (146333/300000 : ℝ) (146333/300000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (146333/300000 : ℝ) y,minorWeight_swap p (146333/300000 : ℝ) (146333/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(146333/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell12Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell12Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (146333/300000:ℚ)) (RatInterval.point_contains (146333/300000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell12Weight47Data.range (RatInterval.point (146333/300000:ℚ)) (RatInterval.point (146333/300000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((108550563/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell12Weight48First (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (146333/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (146333/300000 : ℝ)
  have h2 : (⟨(146333/300000:ℚ), (146333/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (146333/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(53143873356659/10000000000000:ℚ), (17261405386269/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53143873356659,53256791711904)) (right:=powerIntervalFromScaled (23/10:ℚ) (137631938807783,138091243090152)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(53143873356659/10000000000000:ℚ), (69045621545077/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(15252291653361/2500000000000:ℚ), (79540556019929/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1040573256061/10000000000000:ℚ), (1043565650763/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (146333/300000:ℚ) (1040573256061,1043565650763)) (right:=powerIntervalFromScaled (146333/300000:ℚ) (1040573256061,1043565650763)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(4316297866141/10000000000000:ℚ), (270805286373/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14169070507869/2500000000000:ℚ), (154764814173717/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14169070507869/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell12Weight48Second (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((146333/300000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (146333/300000 : ℝ)
  have h0 : (⟨(146333/300000:ℚ), (146333/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (146333/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1040573256061/10000000000000:ℚ), (1043565650763/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (146333/300000:ℚ) (1040573256061,1043565650763)) (right:=powerIntervalFromScaled (146333/300000:ℚ) (1040573256061,1043565650763)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1040573256061/10000000000000:ℚ), (208713130153/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(597289048979/5000000000000:ℚ), (601093814841/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(53143873356659/10000000000000:ℚ), (1664274740997/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53143873356659,53256791711904)) (right:=powerIntervalFromScaled (17/10:ℚ) (53143873356659,53256791711904)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(220440786683421/10000000000000:ℚ), (110561099593913/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-54981905272467/2500000000000:ℚ), (-219238599053739/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-219238599053739/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell12Weight48Data : MinorBoxPowers := ⟨⟨(1040573256061,1043565650763),(1040573256061,1043565650763)⟩,⟨(53143873356659,53256791711904),(53143873356659,53256791711904)⟩,⟨(0,2),(0,2)⟩,⟨(8059493961235,8065533408618),(8059493961235,8065533408618)⟩,⟨(171642642615371,171759605952632),(172260807441895,172378340511614)⟩⟩

private theorem minor310Cell12Weight48 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (146333/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (146333/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(469902659/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (146333/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell12Weight48First p hp y hy)
  have boundY : minorWeight p (146333/300000 : ℝ) y (0 : ℝ)≤minorWeight p (146333/300000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (146333/300000 : ℝ) y,minorWeight_swap p (146333/300000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(146333/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell12Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell12Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (146333/300000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell12Weight48Data.range (RatInterval.point (146333/300000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((469902659/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell12Weight49Corner0 : MinorBoxPowers := ⟨⟨(3082907983260,3087515095092),(3082907983260,3087515095092)⟩,⟨(3082907983260,3087515095092),(3082907983260,3087515095092)⟩,⟨(47257825126845,47351173833828),(47257825126845,47351173833828)⟩,⟨(4231051678206,4243706933249),(4231051678206,4243706933249)⟩,⟨(167607592741801,167720850376072),(168149279453034,168263033218984)⟩⟩
private theorem minor310Cell12Weight49Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (247416641/10000000000 : ℝ)≤minorWeight p (206533/300000 : ℝ) (206533/300000 : ℝ) (491333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (206533/300000:ℚ))
    (RatInterval.point_contains (206533/300000:ℚ)) (RatInterval.point_contains (491333/300000:ℚ))
  have h0 : (((247416641/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight49Corner0.range
    (RatInterval.point (206533/300000:ℚ)) (RatInterval.point (206533/300000:ℚ))
    (RatInterval.point (491333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight49Corner1 : MinorBoxPowers := ⟨⟨(3082907983260,3087515095092),(3082907983260,3087515095092)⟩,⟨(47257825126845,47351173833828),(47257825126845,47351173833828)⟩,⟨(47257825126845,47351173833828),(47257825126845,47351173833828)⟩,⟨(11477229452576,11482740642571),(11477229452576,11482740642571)⟩,⟨(461932189353168,462356636267606),(463456465279730,463882678964397)⟩⟩
private theorem minor310Cell12Weight49Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (247416641/10000000000 : ℝ)≤minorWeight p (206533/300000 : ℝ) (491333/300000 : ℝ) (491333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (206533/300000:ℚ))
    (RatInterval.point_contains (491333/300000:ℚ)) (RatInterval.point_contains (491333/300000:ℚ))
  have h0 : (((247416641/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight49Corner1.range
    (RatInterval.point (206533/300000:ℚ)) (RatInterval.point (491333/300000:ℚ))
    (RatInterval.point (491333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight49Corner2 : MinorBoxPowers := ⟨⟨(47257825126845,47351173833828),(47257825126845,47351173833828)⟩,⟨(3082907983260,3087515095092),(3082907983260,3087515095092)⟩,⟨(47257825126845,47351173833828),(47257825126845,47351173833828)⟩,⟨(11477229452576,11482740642571),(11477229452576,11482740642571)⟩,⟨(461932189353168,462356636267606),(463456465279730,463882678964397)⟩⟩
private theorem minor310Cell12Weight49Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (247416641/10000000000 : ℝ)≤minorWeight p (491333/300000 : ℝ) (206533/300000 : ℝ) (491333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (491333/300000:ℚ))
    (RatInterval.point_contains (206533/300000:ℚ)) (RatInterval.point_contains (491333/300000:ℚ))
  have h0 : (((247416641/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight49Corner2.range
    (RatInterval.point (491333/300000:ℚ)) (RatInterval.point (206533/300000:ℚ))
    (RatInterval.point (491333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight49Corner3 : MinorBoxPowers := ⟨⟨(47257825126845,47351173833828),(47257825126845,47351173833828)⟩,⟨(47257825126845,47351173833828),(47257825126845,47351173833828)⟩,⟨(47257825126845,47351173833828),(47257825126845,47351173833828)⟩,⟨(31040502555697,31163252707037),(31040502555697,31163252707037)⟩,⟨(865709126827982,866635015237440),(868587932448205,869517591490563)⟩⟩
private theorem minor310Cell12Weight49Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (247416641/10000000000 : ℝ)≤minorWeight p (491333/300000 : ℝ) (491333/300000 : ℝ) (491333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (491333/300000:ℚ))
    (RatInterval.point_contains (491333/300000:ℚ)) (RatInterval.point_contains (491333/300000:ℚ))
  have h0 : (((247416641/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight49Corner3.range
    (RatInterval.point (491333/300000:ℚ)) (RatInterval.point (491333/300000:ℚ))
    (RatInterval.point (491333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight49 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(206533/300000:ℚ), (491333/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(206533/300000:ℚ), (491333/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(206533/300000:ℚ), (491333/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (247416641/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(206533/300000:ℚ), (491333/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight49Corner0Sound p hp) (minor310Cell12Weight49Corner1Sound p hp) (minor310Cell12Weight49Corner2Sound p hp) (minor310Cell12Weight49Corner3Sound p hp)


private def minor310Cell12Weight50Corner0 : MinorBoxPowers := ⟨⟨(2517173411073,2521583756354),(2517173411073,2521583756354)⟩,⟨(5664424215391,5668511405677),(5664424215391,5668511405677)⟩,⟨(16173127602043,16183010530914),(16173127602043,16183010530914)⟩,⟨(4907126056841,4919270805832),(4907126056841,4919270805832)⟩,⟨(44705778508663,44721823494855),(44762554138435,44778633119691)⟩⟩
private theorem minor310Cell12Weight50Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (439791469/5000000000 : ℝ)≤minorWeight p (193667/300000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (193667/300000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((439791469/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight50Corner0.range
    (RatInterval.point (193667/300000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight50Corner1 : MinorBoxPowers := ⟨⟨(2517173411073,2521583756354),(2517173411073,2521583756354)⟩,⟨(16173127602043,16183010530914),(16173127602043,16183010530914)⟩,⟨(16173127602043,16183010530914),(16173127602043,16183010530914)⟩,⟨(7201979167106,7210191832283),(7201979167106,7210191832283)⟩,⟨(81742857828122,81784021075237),(81838243643532,81879477805421)⟩⟩
private theorem minor310Cell12Weight50Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (439791469/5000000000 : ℝ)≤minorWeight p (193667/300000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (193667/300000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((439791469/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight50Corner1.range
    (RatInterval.point (193667/300000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight50Corner2 : MinorBoxPowers := ⟨⟨(10915692890410,10916908197512),(10915692890410,10916908197512)⟩,⟨(5664424215391,5668511405677),(5664424215391,5668511405677)⟩,⟨(16173127602043,16183010530914),(16173127602043,16183010530914)⟩,⟨(8388949266703,8394067790039),(8388949266703,8394067790039)⟩,⟨(73592225227298,73627430863150),(73649635093063,73684881961693)⟩⟩
private theorem minor310Cell12Weight50Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (439791469/5000000000 : ℝ)≤minorWeight p (308467/300000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (308467/300000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((439791469/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight50Corner2.range
    (RatInterval.point (308467/300000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight50Corner3 : MinorBoxPowers := ⟨⟨(10915692890410,10916908197512),(10915692890410,10916908197512)⟩,⟨(16173127602043,16183010530914),(16173127602043,16183010530914)⟩,⟨(16173127602043,16183010530914),(16173127602043,16183010530914)⟩,⟨(12303213506278,12312102267781),(12303213506278,12312102267781)⟩,⟨(117529100401681,117598516135943),(117625008225644,117694503610087)⟩⟩
private theorem minor310Cell12Weight50Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (439791469/5000000000 : ℝ)≤minorWeight p (308467/300000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (308467/300000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((439791469/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight50Corner3.range
    (RatInterval.point (308467/300000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight50 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(193667/300000:ℚ), (308467/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (439791469/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight50Corner0Sound p hp) (minor310Cell12Weight50Corner1Sound p hp) (minor310Cell12Weight50Corner2Sound p hp) (minor310Cell12Weight50Corner3Sound p hp)


private def minor310Cell12Weight51Corner0 : MinorBoxPowers := ⟨⟨(5664424215391,5668511405677),(5664424215391,5668511405677)⟩,⟨(5664424215391,5668511405677),(5664424215391,5668511405677)⟩,⟨(10915692890410,10916908197512),(10915692890410,10916908197512)⟩,⟨(6600329844846,6609858275487),(6600329844846,6609858275487)⟩,⟨(38383733061859,38396106232467),(38410994621031,38423383116408)⟩⟩
private theorem minor310Cell12Weight51Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (1206502269/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (308467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (308467/300000:ℚ))
  have h0 : (((1206502269/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (308467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight51Corner1 : MinorBoxPowers := ⟨⟨(5664424215391,5668511405677),(5664424215391,5668511405677)⟩,⟨(16173127602043,16183010530914),(16173127602043,16183010530914)⟩,⟨(10915692890410,10916908197512),(10915692890410,10916908197512)⟩,⟨(9687021993726,9688091595600),(9687021993726,9688091595600)⟩,⟨(73592225227298,73627430863150),(73649635093063,73684881961693)⟩⟩
private theorem minor310Cell12Weight51Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (1206502269/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (308467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (308467/300000:ℚ))
  have h0 : (((1206502269/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (308467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight51Corner2 : MinorBoxPowers := ⟨⟨(16173127602043,16183010530914),(16173127602043,16183010530914)⟩,⟨(5664424215391,5668511405677),(5664424215391,5668511405677)⟩,⟨(10915692890410,10916908197512),(10915692890410,10916908197512)⟩,⟨(9687021993726,9688091595600),(9687021993726,9688091595600)⟩,⟨(73592225227298,73627430863150),(73649635093063,73684881961693)⟩⟩
private theorem minor310Cell12Weight51Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (1206502269/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (308467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (308467/300000:ℚ))
  have h0 : (((1206502269/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (308467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight51Corner3 : MinorBoxPowers := ⟨⟨(16173127602043,16183010530914),(16173127602043,16183010530914)⟩,⟨(16173127602043,16183010530914),(16173127602043,16183010530914)⟩,⟨(10915692890410,10916908197512),(10915692890410,10916908197512)⟩,⟨(14199868567954,14217228125385),(14199868567954,14217228125385)⟩,⟨(117529100401681,117598516135943),(117625008225644,117694503610087)⟩⟩
private theorem minor310Cell12Weight51Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (1206502269/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (308467/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (308467/300000:ℚ))
  have h0 : (((1206502269/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (308467/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight51 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(193667/300000:ℚ), (308467/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1206502269/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(193667/300000:ℚ), (308467/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight51Corner0Sound p hp) (minor310Cell12Weight51Corner1Sound p hp) (minor310Cell12Weight51Corner2Sound p hp) (minor310Cell12Weight51Corner3Sound p hp)


private theorem minor310Cell12Weight52First (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (155833/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (155833/300000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (155833/300000 : ℝ)
  have h2 : (⟨(155833/300000:ℚ), (155833/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (155833/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (159009910657/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (155833/300000:ℚ) (1268750812161,1272079285256)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(12561788003459/2500000000000:ℚ), (50350329508227/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50247152013836,50350329508227)) (right:=powerIntervalFromScaled (167/100:ℚ) (50247152013836,50350329508227)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(12561788003459/2500000000000:ℚ), (51622408793483/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(57683730511883/10000000000000:ℚ), (59469014930093/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1268750812161/10000000000000:ℚ), (159009910657/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (155833/300000:ℚ) (1268750812161,1272079285256)) (right:=powerIntervalFromScaled (155833/300000:ℚ) (1268750812161,1272079285256)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5262778368843/10000000000000:ℚ), (5281673192383/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(104804114639/20000000000:ℚ), (43364989249/8000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (104804114639/20000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell12Weight52Second (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((155833/300000 : ℝ)^p+(167/100 : ℝ)^p) (155833/300000 : ℝ) := by
  let v0 : ℝ := (155833/300000 : ℝ)
  have h0 : (⟨(155833/300000:ℚ), (155833/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (155833/300000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1268750812161/10000000000000:ℚ), (159009910657/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (155833/300000:ℚ) (1268750812161,1272079285256)) (right:=powerIntervalFromScaled (155833/300000:ℚ) (1268750812161,1272079285256)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(12561788003459/2500000000000:ℚ), (50350329508227/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50247152013836,50350329508227)) (right:=powerIntervalFromScaled (167/100:ℚ) (50247152013836,50350329508227)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(51515902825997/10000000000000:ℚ), (51622408793483/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14785064111061/2500000000000:ℚ), (59469014930093/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(5262778368843/10000000000000:ℚ), (5281673192383/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(53858583251861/10000000000000:ℚ), (43364989249/8000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (53858583251861/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell12Weight52Data : MinorBoxPowers := ⟨⟨(1268750812161,1272079285256),(1268750812161,1272079285256)⟩,⟨(1268750812161,1272079285256),(1268750812161,1272079285256)⟩,⟨(50247152013836,50350329508227),(50247152013836,50350329508227)⟩,⟨(2211057105434,2222673409420),(2211057105434,2222673409420)⟩,⟨(164248765235901,164358955941693),(164824144707533,164934859629358)⟩⟩

private theorem minor310Cell12Weight52 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (155833/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (155833/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(338309/25000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (155833/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (155833/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell12Weight52First p hp y hy)
  have boundY : minorWeight p (155833/300000 : ℝ) y (167/100 : ℝ)≤minorWeight p (155833/300000 : ℝ) (155833/300000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (155833/300000 : ℝ) y,minorWeight_swap p (155833/300000 : ℝ) (155833/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(155833/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell12Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell12Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (155833/300000:ℚ)) (RatInterval.point_contains (155833/300000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell12Weight52Data.range (RatInterval.point (155833/300000:ℚ)) (RatInterval.point (155833/300000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((338309/25000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell12Weight53First (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (155833/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (155833/300000 : ℝ)
  have h2 : (⟨(155833/300000:ℚ), (155833/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (155833/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(12561788003459/2500000000000:ℚ), (143848674054513/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50247152013836,50350329508227)) (right:=powerIntervalFromScaled (233/100:ℚ) (143362788393701,143848674054513)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(12561788003459/2500000000000:ℚ), (28769734810903/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(57683730511883/10000000000000:ℚ), (82856836255401/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1268750812161/10000000000000:ℚ), (159009910657/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (155833/300000:ℚ) (1268750812161,1272079285256)) (right:=powerIntervalFromScaled (155833/300000:ℚ) (1268750812161,1272079285256)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5262778368843/10000000000000:ℚ), (5281673192383/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(104804114639/20000000000:ℚ), (160450894141959/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (104804114639/20000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell12Weight53Second (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((155833/300000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (155833/300000 : ℝ)
  have h0 : (⟨(155833/300000:ℚ), (155833/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (155833/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1268750812161/10000000000000:ℚ), (159009910657/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (155833/300000:ℚ) (1268750812161,1272079285256)) (right:=powerIntervalFromScaled (155833/300000:ℚ) (1268750812161,1272079285256)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1268750812161/10000000000000:ℚ), (636039642629/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(36413148309/250000000000:ℚ), (732717668309/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(12561788003459/2500000000000:ℚ), (50350329508227/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50247152013836,50350329508227)) (right:=powerIntervalFromScaled (167/100:ℚ) (50247152013836,50350329508227)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(208425186553391/10000000000000:ℚ), (209054568118159/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-207598042185799/10000000000000:ℚ), (-206959751216773/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-206959751216773/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell12Weight53Data : MinorBoxPowers := ⟨⟨(1268750812161,1272079285256),(1268750812161,1272079285256)⟩,⟨(50247152013836,50350329508227),(50247152013836,50350329508227)⟩,⟨(0,2),(0,2)⟩,⟨(8489250608283,8494079781713),(8489250608283,8494079781713)⟩,⟨(157661597640551,157765821793834),(158210351964411,158315070687586)⟩⟩

private theorem minor310Cell12Weight53 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (155833/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (155833/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(538753883/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (155833/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell12Weight53First p hp y hy)
  have boundY : minorWeight p (155833/300000 : ℝ) y (0 : ℝ)≤minorWeight p (155833/300000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (155833/300000 : ℝ) y,minorWeight_swap p (155833/300000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(155833/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell12Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell12Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (155833/300000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell12Weight53Data.range (RatInterval.point (155833/300000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((538753883/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell12Weight54Corner0 : MinorBoxPowers := ⟨⟨(2471007855243,2475395461309),(2471007855243,2475395461309)⟩,⟨(2471007855243,2475395461309),(2471007855243,2475395461309)⟩,⟨(51627936134304,51735730992378),(51627936134304,51735730992378)⟩,⟨(3599254523281,3612047790164),(3599254523281,3612047790164)⟩,⟨(184545601711249,184674565021808),(185185813028287,185315377510028)⟩⟩
private theorem minor310Cell12Weight54Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (194223197/10000000000 : ℝ)≤minorWeight p (192533/300000 : ℝ) (192533/300000 : ℝ) (505333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (192533/300000:ℚ))
    (RatInterval.point_contains (192533/300000:ℚ)) (RatInterval.point_contains (505333/300000:ℚ))
  have h0 : (((194223197/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight54Corner0.range
    (RatInterval.point (192533/300000:ℚ)) (RatInterval.point (192533/300000:ℚ))
    (RatInterval.point (505333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight54Corner1 : MinorBoxPowers := ⟨⟨(2471007855243,2475395461309),(2471007855243,2475395461309)⟩,⟨(51627936134304,51735730992378),(51627936134304,51735730992378)⟩,⟨(51627936134304,51735730992378),(51627936134304,51735730992378)⟩,⟨(10935753119608,10939162116707),(10935753119608,10939162116707)⟩,⟨(528476935564563,528979585726389),(530328078221056,530832933832218)⟩⟩
private theorem minor310Cell12Weight54Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (194223197/10000000000 : ℝ)≤minorWeight p (192533/300000 : ℝ) (505333/300000 : ℝ) (505333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (192533/300000:ℚ))
    (RatInterval.point_contains (505333/300000:ℚ)) (RatInterval.point_contains (505333/300000:ℚ))
  have h0 : (((194223197/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight54Corner1.range
    (RatInterval.point (192533/300000:ℚ)) (RatInterval.point (505333/300000:ℚ))
    (RatInterval.point (505333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight54Corner2 : MinorBoxPowers := ⟨⟨(51627936134304,51735730992378),(51627936134304,51735730992378)⟩,⟨(2471007855243,2475395461309),(2471007855243,2475395461309)⟩,⟨(51627936134304,51735730992378),(51627936134304,51735730992378)⟩,⟨(10935753119608,10939162116707),(10935753119608,10939162116707)⟩,⟨(528476935564563,528979585726389),(530328078221056,530832933832218)⟩⟩
private theorem minor310Cell12Weight54Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (194223197/10000000000 : ℝ)≤minorWeight p (505333/300000 : ℝ) (192533/300000 : ℝ) (505333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (505333/300000:ℚ))
    (RatInterval.point_contains (192533/300000:ℚ)) (RatInterval.point_contains (505333/300000:ℚ))
  have h0 : (((194223197/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight54Corner2.range
    (RatInterval.point (505333/300000:ℚ)) (RatInterval.point (192533/300000:ℚ))
    (RatInterval.point (505333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight54Corner3 : MinorBoxPowers := ⟨⟨(51627936134304,51735730992378),(51627936134304,51735730992378)⟩,⟨(51627936134304,51735730992378),(51627936134304,51735730992378)⟩,⟨(51627936134304,51735730992378),(51627936134304,51735730992378)⟩,⟨(33108835552715,33247236904610),(33108835552715,33247236904610)⟩,⟨(1004598063567823,1005708352791177),(1008129310224981,1009244350793582)⟩⟩
private theorem minor310Cell12Weight54Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (194223197/10000000000 : ℝ)≤minorWeight p (505333/300000 : ℝ) (505333/300000 : ℝ) (505333/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (505333/300000:ℚ))
    (RatInterval.point_contains (505333/300000:ℚ)) (RatInterval.point_contains (505333/300000:ℚ))
  have h0 : (((194223197/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight54Corner3.range
    (RatInterval.point (505333/300000:ℚ)) (RatInterval.point (505333/300000:ℚ))
    (RatInterval.point (505333/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight54 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(192533/300000:ℚ), (505333/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(192533/300000:ℚ), (505333/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(192533/300000:ℚ), (505333/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (194223197/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(192533/300000:ℚ), (505333/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight54Corner0Sound p hp) (minor310Cell12Weight54Corner1Sound p hp) (minor310Cell12Weight54Corner2Sound p hp) (minor310Cell12Weight54Corner3Sound p hp)


private def minor310Cell12Weight55Corner0 : MinorBoxPowers := ⟨⟨(2317967913246,2322272188695),(2317967913246,2322272188695)⟩,⟨(5349845778994,5354094192645),(5349845778994,5354094192645)⟩,⟨(16837769462517,16848920729335),(16837769462517,16848920729335)⟩,⟨(4663066400810,4675435236328),(4663066400810,4675435236328)⟩,⟨(45172629221870,45188954251694),(45233751019187,45250112799244)⟩⟩
private theorem minor310Cell12Weight55Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (164162827/2000000000 : ℝ)≤minorWeight p (62889/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (62889/100000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((164162827/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight55Corner0.range
    (RatInterval.point (62889/100000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight55Corner1 : MinorBoxPowers := ⟨⟨(2317967913246,2322272188695),(2317967913246,2322272188695)⟩,⟨(16837769462517,16848920729335),(16837769462517,16848920729335)⟩,⟨(16837769462517,16848920729335),(16837769462517,16848920729335)⟩,⟨(7091957334531,7100424067739),(7091957334531,7100424067739)⟩,⟨(86249590119310,86294132533943),(86356877447248,86401501006570)⟩⟩
private theorem minor310Cell12Weight55Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (164162827/2000000000 : ℝ)≤minorWeight p (62889/100000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (62889/100000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((164162827/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight55Corner1.range
    (RatInterval.point (62889/100000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight55Corner2 : MinorBoxPowers := ⟨⟨(11482439432331,11484456459388),(11482439432331,11484456459388)⟩,⟨(5349845778994,5354094192645),(5349845778994,5354094192645)⟩,⟨(16837769462517,16848920729335),(16837769462517,16848920729335)⟩,⟨(8369179023133,8374354091483),(8369179023133,8374354091483)⟩,⟨(77090757361677,77128495010253),(77157856112512,77195642700601)⟩⟩
private theorem minor310Cell12Weight55Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (164162827/2000000000 : ℝ)≤minorWeight p (104489/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (104489/100000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((164162827/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight55Corner2.range
    (RatInterval.point (104489/100000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight55Corner3 : MinorBoxPowers := ⟨⟨(11482439432331,11484456459388),(11482439432331,11484456459388)⟩,⟨(16837769462517,16848920729335),(16837769462517,16848920729335)⟩,⟨(16837769462517,16848920729335),(16837769462517,16848920729335)⟩,⟨(12717846005202,12728504262093),(12717846005202,12728504262093)⟩,⟨(126323662677611,126400458333367),(126438134600879,126515027306335)⟩⟩
private theorem minor310Cell12Weight55Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (164162827/2000000000 : ℝ)≤minorWeight p (104489/100000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (104489/100000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((164162827/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight55Corner3.range
    (RatInterval.point (104489/100000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight55 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(62889/100000:ℚ), (104489/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (164162827/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight55Corner0Sound p hp) (minor310Cell12Weight55Corner1Sound p hp) (minor310Cell12Weight55Corner2Sound p hp) (minor310Cell12Weight55Corner3Sound p hp)


private def minor310Cell12Weight56Corner0 : MinorBoxPowers := ⟨⟨(5349845778994,5354094192645),(5349845778994,5354094192645)⟩,⟨(5349845778994,5354094192645),(5349845778994,5354094192645)⟩,⟨(11482439432331,11484456459388),(11482439432331,11484456459388)⟩,⟨(6330341158327,6340399237521),(6330341158327,6340399237521)⟩,⟨(38202733524985,38215005066685),(38233201009723,38245489644157)⟩⟩
private theorem minor310Cell12Weight56Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (57792167/500000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (104489/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (104489/100000:ℚ))
  have h0 : (((57792167/500000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (104489/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight56Corner1 : MinorBoxPowers := ⟨⟨(5349845778994,5354094192645),(5349845778994,5354094192645)⟩,⟨(16837769462517,16848920729335),(16837769462517,16848920729335)⟩,⟨(11482439432331,11484456459388),(11482439432331,11484456459388)⟩,⟨(9627679631602,9628948123453),(9627679631602,9628948123453)⟩,⟨(77090757361677,77128495010253),(77157856112512,77195642700601)⟩⟩
private theorem minor310Cell12Weight56Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (57792167/500000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (104489/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (104489/100000:ℚ))
  have h0 : (((57792167/500000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (104489/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight56Corner2 : MinorBoxPowers := ⟨⟨(16837769462517,16848920729335),(16837769462517,16848920729335)⟩,⟨(5349845778994,5354094192645),(5349845778994,5354094192645)⟩,⟨(11482439432331,11484456459388),(11482439432331,11484456459388)⟩,⟨(9627679631602,9628948123453),(9627679631602,9628948123453)⟩,⟨(77090757361677,77128495010253),(77157856112512,77195642700601)⟩⟩
private theorem minor310Cell12Weight56Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (57792167/500000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (104489/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (104489/100000:ℚ))
  have h0 : (((57792167/500000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (104489/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight56Corner3 : MinorBoxPowers := ⟨⟨(16837769462517,16848920729335),(16837769462517,16848920729335)⟩,⟨(16837769462517,16848920729335),(16837769462517,16848920729335)⟩,⟨(11482439432331,11484456459388),(11482439432331,11484456459388)⟩,⟨(14623155181689,14642530753158),(14623155181689,14642530753158)⟩,⟨(126323662677611,126400458333367),(126438134600879,126515027306335)⟩⟩
private theorem minor310Cell12Weight56Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (57792167/500000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (104489/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (104489/100000:ℚ))
  have h0 : (((57792167/500000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (104489/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight56 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(62889/100000:ℚ), (104489/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (57792167/500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(62889/100000:ℚ), (104489/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight56Corner0Sound p hp) (minor310Cell12Weight56Corner1Sound p hp) (minor310Cell12Weight56Corner2Sound p hp) (minor310Cell12Weight56Corner3Sound p hp)


private theorem minor310Cell12Weight57First (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (55111/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (55111/100000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (55111/100000 : ℝ)
  have h2 : (⟨(55111/100000:ℚ), (55111/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55111/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (766281156183/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (55111/100000:ℚ) (1528914131080,1532562312366)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(47460076471717/10000000000000:ℚ), (5944260342001/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47460076471717,47554082736008)) (right:=powerIntervalFromScaled (41/25:ℚ) (47460076471717,47554082736008)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(47460076471717/10000000000000:ℚ), (24543322524187/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(54484167789531/10000000000000:ℚ), (56547815095727/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(38222853277/250000000000:ℚ), (766281156183/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (55111/100000:ℚ) (1528914131080,1532562312366)) (right:=powerIntervalFromScaled (55111/100000:ℚ) (1528914131080,1532562312366)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6341935815719/10000000000000:ℚ), (397699920059/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(48120969068587/10000000000000:ℚ), (6275734910001/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (48120969068587/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell12Weight57Second (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((55111/100000 : ℝ)^p+(41/25 : ℝ)^p) (55111/100000 : ℝ) := by
  let v0 : ℝ := (55111/100000 : ℝ)
  have h0 : (⟨(55111/100000:ℚ), (55111/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55111/100000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(38222853277/250000000000:ℚ), (766281156183/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (55111/100000:ℚ) (1528914131080,1532562312366)) (right:=powerIntervalFromScaled (55111/100000:ℚ) (1528914131080,1532562312366)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(47460076471717/10000000000000:ℚ), (5944260342001/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47460076471717,47554082736008)) (right:=powerIntervalFromScaled (41/25:ℚ) (47460076471717,47554082736008)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(48988990602797/10000000000000:ℚ), (24543322524187/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(5623936121201/1000000000000:ℚ), (56547815095727/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(6341935815719/10000000000000:ℚ), (397699920059/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(24938081245533/5000000000000:ℚ), (6275734910001/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (24938081245533/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell12Weight57Data : MinorBoxPowers := ⟨⟨(1528914131080,1532562312366),(1528914131080,1532562312366)⟩,⟨(1528914131080,1532562312366),(1528914131080,1532562312366)⟩,⟨(47460076471717,47554082736008),(47460076471717,47554082736008)⟩,⟨(2534037418343,2546144909689),(2534037418343,2546144909689)⟩,⟨(152557233142349,152656879102748),(153072246374463,153172352423684)⟩⟩

private theorem minor310Cell12Weight57 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (55111/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (55111/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(83448843/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (55111/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (55111/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell12Weight57First p hp y hy)
  have boundY : minorWeight p (55111/100000 : ℝ) y (41/25 : ℝ)≤minorWeight p (55111/100000 : ℝ) (55111/100000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (55111/100000 : ℝ) y,minorWeight_swap p (55111/100000 : ℝ) (55111/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(55111/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell12Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell12Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (55111/100000:ℚ)) (RatInterval.point_contains (55111/100000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell12Weight57Data.range (RatInterval.point (55111/100000:ℚ)) (RatInterval.point (55111/100000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((83448843/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell12Weight58First (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (55111/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (55111/100000 : ℝ)
  have h2 : (⟨(55111/100000:ℚ), (55111/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55111/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(47460076471717/10000000000000:ℚ), (149767863126241/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47460076471717,47554082736008)) (right:=powerIntervalFromScaled (59/25:ℚ) (149254345842896,149767863126241)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(47460076471717/10000000000000:ℚ), (149767863126243/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(54484167789531/10000000000000:ℚ), (21566572290179/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(38222853277/250000000000:ℚ), (766281156183/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (55111/100000:ℚ) (1528914131080,1532562312366)) (right:=powerIntervalFromScaled (55111/100000:ℚ) (1528914131080,1532562312366)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6341935815719/10000000000000:ℚ), (397699920059/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(48120969068587/10000000000000:ℚ), (166190642505713/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (48120969068587/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell12Weight58Second (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((55111/100000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (55111/100000 : ℝ)
  have h0 : (⟨(55111/100000:ℚ), (55111/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55111/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(287/250:ℚ), (144/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1037/250:ℚ), (519/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(38222853277/250000000000:ℚ), (766281156183/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (55111/100000:ℚ) (1528914131080,1532562312366)) (right:=powerIntervalFromScaled (55111/100000:ℚ) (1528914131080,1532562312366)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(38222853277/250000000000:ℚ), (95785144523/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1755193422479/10000000000000:ℚ), (220688972981/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(47460076471717/10000000000000:ℚ), (5944260342001/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47460076471717,47554082736008)) (right:=powerIntervalFromScaled (41/25:ℚ) (47460076471717,47554082736008)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(98432198602341/5000000000000:ℚ), (98722275759953/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-195689358097427/10000000000000:ℚ), (-97549442710417/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-97549442710417/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell12Weight58Data : MinorBoxPowers := ⟨⟨(1528914131080,1532562312366),(1528914131080,1532562312366)⟩,⟨(47460076471717,47554082736008),(47460076471717,47554082736008)⟩,⟨(0,2),(0,2)⟩,⟨(8900340560615,8903941462752),(8900340560615,8903941462752)⟩,⟨(144870150086684,144962979122711),(145356311946623,145449569267476)⟩⟩

private theorem minor310Cell12Weight58 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (55111/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (55111/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(614615327/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (55111/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell12Weight58First p hp y hy)
  have boundY : minorWeight p (55111/100000 : ℝ) y (0 : ℝ)≤minorWeight p (55111/100000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (55111/100000 : ℝ) y,minorWeight_swap p (55111/100000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(55111/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell12Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell12Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (55111/100000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell12Weight58Data.range (RatInterval.point (55111/100000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((614615327/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell12Weight59Corner0 : MinorBoxPowers := ⟨⟨(1947737948379,1951785722820),(1947737948379,1951785722820)⟩,⟨(1947737948379,1951785722820),(1947737948379,1951785722820)⟩,⟨(56266000519380,56389642927194),(56266000519380,56389642927194)⟩,⟨(3024628635453,3037213219696),(3024628635453,3037213219696)⟩,⟨(204680795701045,204828912361898),(205435378740443,205584222731497)⟩⟩
private theorem minor310Cell12Weight59Corner0Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (147123577/10000000000 : ℝ)≤minorWeight p (59511/100000 : ℝ) (59511/100000 : ℝ) (173111/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (59511/100000:ℚ))
    (RatInterval.point_contains (59511/100000:ℚ)) (RatInterval.point_contains (173111/100000:ℚ))
  have h0 : (((147123577/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight59Corner0.range
    (RatInterval.point (59511/100000:ℚ)) (RatInterval.point (59511/100000:ℚ))
    (RatInterval.point (173111/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight59Corner1 : MinorBoxPowers := ⟨⟨(1947737948379,1951785722820),(1947737948379,1951785722820)⟩,⟨(56266000519380,56389642927194),(56266000519380,56389642927194)⟩,⟨(56266000519380,56389642927194),(56266000519380,56389642927194)⟩,⟨(10347474298187,10348705878394),(10347474298187,10348705878394)⟩,⟨(604142514494042,604736522394271),(606375561797742,606972301886624)⟩⟩
private theorem minor310Cell12Weight59Corner1Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (147123577/10000000000 : ℝ)≤minorWeight p (59511/100000 : ℝ) (173111/100000 : ℝ) (173111/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (59511/100000:ℚ))
    (RatInterval.point_contains (173111/100000:ℚ)) (RatInterval.point_contains (173111/100000:ℚ))
  have h0 : (((147123577/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight59Corner1.range
    (RatInterval.point (59511/100000:ℚ)) (RatInterval.point (173111/100000:ℚ))
    (RatInterval.point (173111/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight59Corner2 : MinorBoxPowers := ⟨⟨(56266000519380,56389642927194),(56266000519380,56389642927194)⟩,⟨(1947737948379,1951785722820),(1947737948379,1951785722820)⟩,⟨(56266000519380,56389642927194),(56266000519380,56389642927194)⟩,⟨(10347474298187,10348705878394),(10347474298187,10348705878394)⟩,⟨(604142514494042,604736522394271),(606375561797742,606972301886624)⟩⟩
private theorem minor310Cell12Weight59Corner2Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (147123577/10000000000 : ℝ)≤minorWeight p (173111/100000 : ℝ) (59511/100000 : ℝ) (173111/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (173111/100000:ℚ))
    (RatInterval.point_contains (59511/100000:ℚ)) (RatInterval.point_contains (173111/100000:ℚ))
  have h0 : (((147123577/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight59Corner2.range
    (RatInterval.point (173111/100000:ℚ)) (RatInterval.point (59511/100000:ℚ))
    (RatInterval.point (173111/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell12Weight59Corner3 : MinorBoxPowers := ⟨⟨(56266000519380,56389642927194),(56266000519380,56389642927194)⟩,⟨(56266000519380,56389642927194),(56266000519380,56389642927194)⟩,⟨(56266000519380,56389642927194),(56266000519380,56389642927194)⟩,⟨(35252784907355,35407888460126),(35252784907355,35407888460126)⟩,⟨(1161038551406208,1162362049593816),(1165333981907881,1166663408924094)⟩⟩
private theorem minor310Cell12Weight59Corner3Sound (p : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p) :
    (147123577/10000000000 : ℝ)≤minorWeight p (173111/100000 : ℝ) (173111/100000 : ℝ) (173111/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell12Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (173111/100000:ℚ))
    (RatInterval.point_contains (173111/100000:ℚ)) (RatInterval.point_contains (173111/100000:ℚ))
  have h0 : (((147123577/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell12Weight59Corner3.range
    (RatInterval.point (173111/100000:ℚ)) (RatInterval.point (173111/100000:ℚ))
    (RatInterval.point (173111/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell12Weight59 (p x y z : ℝ) (hp : (⟨(787/250:ℚ), (394/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(59511/100000:ℚ), (173111/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(59511/100000:ℚ), (173111/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(59511/100000:ℚ), (173111/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (147123577/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(787/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(59511/100000:ℚ), (173111/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell12Weight59Corner0Sound p hp) (minor310Cell12Weight59Corner1Sound p hp) (minor310Cell12Weight59Corner2Sound p hp) (minor310Cell12Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((243667/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((258467/300000 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1587477701/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((243667/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((258467/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (959627703/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((37033/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((60833/300000 : ℚ) : ℝ))) (hy : (((37033/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((60833/300000 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(3525819/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((37033/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((60833/300000 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((37033/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((60833/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37033/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(96012381/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((332533/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((365333/300000 : ℚ) : ℝ))) (hy : (((332533/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((365333/300000 : ℚ) : ℝ))) (hz : (((332533/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((365333/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (870444249/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((238667/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((263467/300000 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (30226791/200000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((238667/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((263467/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (182637977/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((27533/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((70333/300000 : ℚ) : ℝ))) (hy : (((27533/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((70333/300000 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(5327287/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((27533/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((70333/300000 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((27533/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((70333/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(27533/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(120785867/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((318533/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((379333/300000 : ℚ) : ℝ))) (hy : (((318533/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((379333/300000 : ℚ) : ℝ))) (hz : (((318533/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((379333/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (777347379/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((77889/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((89489/100000 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (717605151/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((77889/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((89489/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1739324183/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((6011/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((26611/100000 : ℚ) : ℝ))) (hy : (((6011/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((26611/100000 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(482511/312500000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((6011/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((26611/100000 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((6011/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((26611/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(6011/100000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(74427531/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((101511/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((131111/100000 : ℚ) : ℝ))) (hy : (((101511/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((131111/100000 : ℚ) : ℝ))) (hz : (((101511/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((131111/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (13941193/200000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((228667/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((273467/300000 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (271930423/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((228667/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((273467/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (828822591/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((8533/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((89333/300000 : ℚ) : ℝ))) (hy : (((8533/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((89333/300000 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(4332683/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((8533/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((89333/300000 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((8533/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((89333/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(8533/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(180560209/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((290533/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((407333/300000 : ℚ) : ℝ))) (hy : (((290533/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((407333/300000 : ℚ) : ℝ))) (hz : (((290533/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((407333/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (627452417/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((223667/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((278467/300000 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (321289241/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((223667/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((278467/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1580938793/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((98833/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((98833/300000 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(14808697/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((98833/300000 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((98833/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(27034539/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((276533/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((421333/300000 : ℚ) : ℝ))) (hy : (((276533/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((421333/300000 : ℚ) : ℝ))) (hz : (((276533/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((421333/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (17524023/312500000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((72889/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((94489/100000 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1212146733/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((72889/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((94489/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (301767307/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((36111/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((36111/100000 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(39637759/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((36111/100000 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((36111/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(16025587/625000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((87511/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((145111/100000 : ℚ) : ℝ))) (hy : (((87511/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((145111/100000 : ℚ) : ℝ))) (hz : (((87511/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((145111/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (241634437/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((213667/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((288467/300000 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1140975159/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((213667/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((288467/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (90062617/625000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((117833/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((117833/300000 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(26051497/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((117833/300000 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((117833/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(301388299/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((248533/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((449333/300000 : ℚ) : ℝ))) (hy : (((248533/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((449333/300000 : ℚ) : ℝ))) (hz : (((248533/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((449333/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (413029277/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((208667/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((293467/300000 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (535965623/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((208667/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((293467/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (275425411/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((127333/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((127333/300000 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(16858377/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((127333/300000 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((127333/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(14066403/400000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((234533/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((463333/300000 : ℚ) : ℝ))) (hy : (((234533/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((463333/300000 : ℚ) : ℝ))) (hz : (((234533/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((463333/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (350426869/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((67889/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((99489/100000 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (62827733/625000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((67889/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((99489/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (52677213/400000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((45611/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((45611/100000 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(17217443/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((45611/100000 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((45611/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(203840469/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((73511/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((159111/100000 : ℚ) : ℝ))) (hy : (((73511/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((159111/100000 : ℚ) : ℝ))) (hz : (((73511/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((159111/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (73839903/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((198667/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((303467/300000 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (117635781/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((198667/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((303467/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (63006451/500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((146333/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((146333/300000 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(108550563/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((146333/300000 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((146333/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(469902659/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((206533/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((491333/300000 : ℚ) : ℝ))) (hy : (((206533/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((491333/300000 : ℚ) : ℝ))) (hz : (((206533/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((491333/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (247416641/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((193667/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((308467/300000 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (439791469/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((193667/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((308467/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1206502269/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((155833/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((155833/300000 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(338309/25000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((155833/300000 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((155833/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(538753883/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((192533/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((505333/300000 : ℚ) : ℝ))) (hy : (((192533/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((505333/300000 : ℚ) : ℝ))) (hz : (((192533/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((505333/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (194223197/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((62889/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((104489/100000 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (164162827/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((62889/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((104489/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (57792167/500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((55111/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((55111/100000 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(83448843/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((55111/100000 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((55111/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(614615327/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((787/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((394/125 : ℚ) : ℝ)))
    (hx : (((59511/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((173111/100000 : ℚ) : ℝ))) (hy : (((59511/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((173111/100000 : ℚ) : ℝ))) (hz : (((59511/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((173111/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (147123577/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell12Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell12Weight59⟩

#print axioms solution
